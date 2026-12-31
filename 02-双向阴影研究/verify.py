"""Run the packaged Python checks and compare Lean source digests.

Requires Python 3.10 or later. Does not invoke any certificate generators.
This command does not recompile Lean. See README.md for the seven Lean drivers.
"""
from pathlib import Path
from hashlib import sha256
import ast
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
CHECKS,LEAN=ROOT/"checks",ROOT/"lean"
if sys.version_info < (3,10):
    raise SystemExit("Use Python 3.10 or later.")
if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Enable assertions by removing -O and PYTHONOPTIMIZE.")

def lean_digests():
    modules=set()
    drivers=sorted(LEAN.glob("verify_*.py"))
    assert len(drivers)>=7
    for driver in drivers:
        obj=ast.parse(driver.read_text(encoding="utf-8-sig"))
        defs=[ast.literal_eval(x.value) for x in obj.body if isinstance(x,ast.Assign)
              and any(getattr(t,"id",None)=="EXPECTED" for t in x.targets)]
        assert len(defs)==1, driver.name
        for module, expected in defs[0].items():
            name=module+".lean"
            actual=sha256((LEAN/name).read_bytes().replace(b"\r\n",b"\n")).hexdigest()
            if actual != expected:
                raise RuntimeError(f"{driver.name} {name}: source digest does not match")
            modules.add(name)
    assert modules=={f.name for f in LEAN.glob("*.lean")}
    print("Verified the LF-normalized SHA-256 of",len(modules),
          "Lean sources against",len(drivers),"drivers. No Lean compilation here.",flush=True)

def main():
    lean_digests()
    files=sorted(CHECKS.glob('check_*.py'))+[CHECKS/'polynomial-check.py',
                                           CHECKS/'review_multiscale.py',CHECKS/'crosscheck_small_deficit.py',CHECKS/'crosscheck_three_blocks.py']
    args={"check_flat.py":[9,10],"check_run.py":range(2,10),
          "check_linear.py":range(2,9),"check_extended.py":range(10,15),"check_moments.py":range(10,15)}
    env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1")
    for no,f in enumerate(files,1):
        print(f"\n[{no}/{len(files)}] {f.name}",flush=True)
        p=subprocess.run([sys.executable,"-B","-u",f.name,*map(str,args.get(f.name,()))],
                         cwd=CHECKS,env=env,encoding="utf-8",
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout.rstrip(),flush=True)
        p.check_returncode()
    print("\nPASS:",len(files),"verification programs completed.",flush=True)

if __name__=="__main__":
    main()
