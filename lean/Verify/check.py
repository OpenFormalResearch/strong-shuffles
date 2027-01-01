#!/usr/bin/env python3
"""Compile only the local source closure, then inspect and replay all its declarations."""
from pathlib import Path
import argparse, os, sys, re, hashlib, datetime, subprocess, concurrent.futures
assert __debug__
root = Path(__file__).resolve().parents[1]
os.chdir(root)
parser=argparse.ArgumentParser()
parser.add_argument('modules',nargs='+')
parser.add_argument('--jobs',type=int,default=2)
parser.add_argument('--output',type=Path)
parser.add_argument('--list',action='store_true')
parser.add_argument('--overlay',action='store_true')
args=parser.parse_args()
if not 1 <= args.jobs <= 2: parser.error('--jobs must be 1 or 2')
deps={}
def src(m):
    assert re.fullmatch(r'[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*',m),m
    return Path(m.replace('.','/')+'.lean')
def read(m,ancestors=()):
    if m in deps:return
    if m in ancestors:raise ValueError('cycle '+m)
    s=src(m).read_text()
    raw=re.sub(r'/-.*?-/','',s,flags=re.S)
    raw=re.sub(r'--[^\n]*','',raw)
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by)\b',raw):
        raise ValueError('rejected token in '+m)
    imports=re.findall(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)',raw)
    ds=[i for i in imports if not i.startswith(('Mathlib.','Init.'))]
    for i in ds:read(i,ancestors+(m,))
    deps[m]=ds
for name in args.modules:read(name)
files = [src(m) for m in deps]+[Path(x) for x in ('lean-toolchain','local.sh','lock.py','fill_local.py','Verify/check.py','Verify/AllAxioms.lean','Verify/Replay.lean')]
if args.list:
    for f in files:print(f)
    sys.exit()
ts=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
out=(args.output or Path('audit-'+ts)).resolve()
out.mkdir(parents=True,exist_ok=False)
print('Audit',out,flush=True)
build=out/'build'
build.mkdir()
env=dict(os.environ, PROOF_BUILD=str(build))
def run(cmd,log):
    with (out/log).open('wb') as f:
        ret=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env)
    if ret.returncode:
        print((out/log).read_text(errors='replace')[-2800:],flush=True)
        raise RuntimeError('failure in '+log)
def digest():
    return ''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+str(f)+'\n' for f in files)
baseline=digest()
(out/'sources.sha256').write_text(baseline)
(out/'modules.txt').write_text('\n'.join(deps)+'\n')
run(['sh','local.sh','--version'],'version.txt')
if args.overlay:
    env['MATHLIB_OVERLAY']=str(out/'.build-mathlib')
    run([sys.executable,'-B','fill_local.py']+[str(src(m)) for m in deps],'mathlib.log')
def compile_lean(m):
    d=build/src(m).with_suffix('.olean')
    d.parent.mkdir(parents=True,exist_ok=True)
    run(['sh','local.sh','-o',str(d),str(src(m))],m+'.log')
    return m
pending=set(deps)
done=set()
jobs={}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
    while pending or jobs:
        for m in sorted(pending):
            if len(jobs)>=args.jobs:break
            if set(deps[m])<=done:
                jobs[ex.submit(compile_lean,m)]=m
                pending.remove(m)
        if not jobs:raise RuntimeError('compilation stalled')
        for fut in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED).done:
            m=fut.result()
            jobs.pop(fut)
            done.add(m)
            print('compiled',len(done),len(deps),m,flush=True)
for cmd,name in [('AllAxioms','axioms.tsv'),('Replay','replay.tsv')]:
    run(['sh','local.sh','--run','Verify/'+cmd+'.lean',*deps],name)
    last=(out/name).read_text().splitlines()[-1]
    print(cmd,last,flush=True)
    assert last.startswith('PASS'),last
    cells=last.split()
    assert int(cells[1])==len(deps),last
    if cmd=='AllAxioms':
        checked=int(cells[2])
    else:
        assert len(cells)==4 and int(cells[2])==checked and int(cells[3])==0,last
assert digest()==baseline,'source changed during audit'
(out/'complete.txt').write_text('PASS\n'+'\n'.join(args.modules)+'\n')
print('clean build, axiom inventory, replay and source stability passed',flush=True)
