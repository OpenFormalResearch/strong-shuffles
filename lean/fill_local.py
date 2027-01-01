"""Rebuild missing Mathlib modules from the pinned read-only tree in a local overlay."""
from pathlib import Path
import os,sys,subprocess,re,hashlib,concurrent.futures
r=Path(__file__).resolve().parent
os.chdir(r)
p=Path(os.environ.get('PROOF_PACKAGES','./.lake/packages')).resolve()
src=p/'mathlib'
old=src/'.lake/build/lib/lean'
out=Path(os.environ.get('MATHLIB_OVERLAY',r/'.build-mathlib')).resolve()
out.mkdir(parents=True,exist_ok=True)
roots=[old]+[x/'.lake/build/lib/lean' for x in p.iterdir() if x.name!='mathlib' and (x/'.lake/build/lib/lean').is_dir()]
def depends(f):
    s=f.read_text()
    s=re.sub(r'/-.*?-/','',s,flags=re.S)
    return set(re.findall(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)',s))
def rel(k,suffix='.olean'):
    return Path(k.replace('.','/')+suffix)
need={}
def find(k):
    if (old/rel(k)).is_file() or k in need:return
    sf=src/rel(k,'.lean')
    if not sf.exists(): raise ValueError(k)
    need[k]=depends(sf)
    for q in need[k]:find(q)
if not sys.argv[1:]: raise ValueError('provide module paths')
for arg in sys.argv[1:]:
    if arg.endswith('.lean'):
        for k in depends(Path(arg)):find(k)
    else:find(arg)
print('additional Mathlib modules:',len(need),flush=True)
if 'PLAN' in os.environ:
    print(sorted(need)[:24])
    sys.exit()
# Only copy the directory structure on paths to missing modules.
# Sibling directories remain read-only links to the pinned prebuilt tree.
parents={p for m in need for p in rel(m).parents if p != Path('.')}
for sub in sorted(parents, key=lambda p: len(p.parts)):
    folder=out/sub
    if folder.is_symlink(): raise ValueError('fresh overlay required')
    folder.mkdir(exist_ok=True,parents=True)
    if not (old/sub).is_dir(): continue
    for srcfile in (old/sub).iterdir():
        if srcfile.relative_to(old) in parents: continue
        target=folder/srcfile.name
        if not target.exists(): target.symlink_to(srcfile,target_is_directory=srcfile.is_dir())
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[out]+roots)),LEAN_NUM_THREADS='1')
pending={k:{x for x in ds if x in need and not (out/rel(x)).exists()} for k,ds in need.items() if not (out/rel(k)).exists()}
def build(k):
    sf=src/rel(k,'.lean')
    dst=out/rel(k)
    dst.parent.mkdir(exist_ok=True,parents=True)
    result=subprocess.run([sys.executable,'-B',str(r/'lock.py'),os.environ.get('PROOF_LEAN',str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')),'-j1','-DautoImplicit=false','-DwarningAsError=false','-o',str(dst),str(rel(k,'.lean'))],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if result.returncode: print('ERROR',k,result.stdout.decode()[:3100],flush=True)
    return result.returncode,k
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get('WORKERS','1'))) as pool:
    jobs={}
    while pending or jobs:
        free=2-len(jobs)
        for k in [a for a,b in pending.items() if not b][:free]:
            del pending[k]
            jobs[pool.submit(build,k)]=k
        if not jobs:raise ValueError(str(pending)[:600])
        for job in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED).done:
            rc,k=job.result();del jobs[job]
            if rc:sys.exit(rc)
            print('built',k,'remaining',len(pending)+len(jobs),flush=True)
            for v in pending.values():v.discard(k)
with open('overlay.tsv','w') as f:
    for k in sorted(need):
        print(k,hashlib.sha256((src/rel(k,'.lean')).read_bytes()).hexdigest(),file=f,sep='\t')
print('PASS',len(need))
