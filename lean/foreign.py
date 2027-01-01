"""Digest main Lean source directories, excluding compiled outputs."""
from pathlib import Path
import hashlib, json, sys
def fingerprint(packages):
    result={}
    for name, stem in [('mathlib','Mathlib'),('batteries','Batteries'),('Qq','Qq'),('plausible','Plausible'),('proofwidgets','ProofWidgets'),('importGraph','ImportGraph'),('LeanSearchClient','LeanSearchClient'),('aesop','Aesop'),('Cli','Cli')]:
        base=packages/name
        files=[base/(stem+'.lean')]+sorted((base/stem).rglob('*.lean'))
        md=hashlib.sha256()
        for f in files:
            md.update(f.relative_to(base).as_posix().encode()+b'\x00'+hashlib.sha256(f.read_bytes()).digest())
        result[name]={'files':len(files),'tree_sha256':md.hexdigest()}
    return result
if __name__=='__main__':
    print(json.dumps(fingerprint(Path(sys.argv[1])),indent=2,sort_keys=True))
