#!/usr/bin/env python3
"""Offline audit of a read-only release. Each invocation creates an empty build."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from foreign import fingerprint

def require(ok, msg):
    if not ok: raise SystemExit('FAIL: '+str(msg))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def manifest():
    entries={}
    for line in (ROOT/'INPUTS.sha256').read_text().splitlines():
        sha,name=line.split('  ',1)
        f=ROOT/name
        require(not Path(name).is_absolute() and '..' not in Path(name).parts, name)
        require(f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(ROOT), name)
        require(name not in entries and digest(f)==sha, 'changed input '+name)
        entries[name]=sha
    return entries

def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check-inputs',action='store_true',help='verify input hashes and the project closure only')
    ap.add_argument('--output',type=Path,help='new directory for build, overlay and reports')
    args=ap.parse_args()
    require(sys.version_info>=(3,9),'Python 3.9 or newer is required')
    orig=manifest()
    mods=(ROOT/'roots.txt').read_text().split()
    cmd=[sys.executable,'-B','Verify/check.py',*mods]
    env=dict(os.environ)
    for k in ['PLAN','LEAN_PATH','LEAN_SRC_PATH','PYTHONOPTIMIZE','PYTHONPATH','PYTHONHOME','MATHLIB_OVERLAY','PROOF_BUILD','PROOF_LOCK_DIR']:
        env.pop(k,None)
    env.update(LEAN_NUM_THREADS='1',WORKERS='1',PYTHONDONTWRITEBYTECODE='1')
    declared=set(subprocess.check_output(cmd+['--list'],cwd=ROOT,env=env,text=True).splitlines())
    proofs={name for name in orig if name.endswith('.lean') and not name.startswith('Verify/')}
    require(declared<=set(orig),'unlocked dependency')
    require({name for name in declared if name.endswith('.lean') and not name.startswith('Verify/')}==proofs,
            'some project modules are outside the declared closure')
    print('Locked inputs:',len(orig),'project modules:',len(proofs),flush=True)
    if args.check_inputs:
        print('PASS input inventory only')
        return
    packages=Path(os.environ.get('PROOF_PACKAGES',ROOT/'.lake/packages')).expanduser().resolve()
    require((packages/'mathlib/.lake/build/lib/lean/Mathlib').is_dir(),
            'set PROOF_PACKAGES to a prebuilt .lake/packages directory')
    require(':' not in str(packages),'choose a package path without a colon')
    pins=json.loads((ROOT/'dependencies.json').read_text())
    pinned_sources=json.loads((ROOT/'source-tree.json').read_text())
    have=fingerprint(packages)
    require(have==pinned_sources,'dependency source mismatch in '+str([x for x in have if have[x]!=pinned_sources[x]]))
    tool=Path(os.environ.get('PROOF_LEAN',Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')).expanduser().resolve()
    require(tool.is_file(),'set PROOF_LEAN to the absolute path to the pinned Lean executable')
    v=subprocess.check_output([str(tool),'--version'],text=True,env=env).strip()
    print(v,flush=True)
    require(pins['lean_commit'] in v and '4.36.0' in v,'wrong Lean commit')
    dest=args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='proof-check-')).resolve()
    if args.output:dest.mkdir(parents=True,exist_ok=False)
    require(':' not in str(dest),'choose a build path without a colon')
    print('Fresh build:',dest,flush=True)
    for name in orig:
        if name.startswith('expected/'):continue
        output=dest/name
        output.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/name,output)
        require(digest(output)==orig[name],name)
    env.update(PROOF_PACKAGES=str(packages),PROOF_LEAN=str(tool),PROOF_LOCK_DIR=str(dest/'.locks'))
    subprocess.run(cmd+['--overlay','--jobs','1','--output','audit'],cwd=dest,env=env,check=True)
    out=dest/'audit'
    env.update(PROOF_BUILD=str(out/'build'),MATHLIB_OVERLAY=str(out/'.build-mathlib'))
    with (out/'endpoints.txt').open('wb') as fp:
        subprocess.run(['sh','local.sh','Verify/Endpoints.lean'],cwd=dest,env=env,stdout=fp,stderr=subprocess.STDOUT,check=True)
    for name in ['modules.txt','axioms.tsv','replay.tsv','endpoints.txt']:
        require((out/name).read_bytes()==(ROOT/'expected'/name).read_bytes(),'reference mismatch '+name)
    require(orig==manifest(),'the source bundle changed during the audit')
    for name,sha in orig.items():
        if not name.startswith('expected/'):require(digest(dest/name)==sha, 'changed staging file '+name)
    print('PASS locked inputs, clean compilation, full axiom inventory, kernel replay and endpoint comparison')
if __name__=='__main__':
    run()
