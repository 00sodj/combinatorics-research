"""Compile and replay the three Li-Wu files. Run under "lake env python".

No network or third-party Python packages are needed by this driver.
The Lean environment must provide the matching Mathlib build.
"""
from pathlib import Path
from hashlib import sha256
import argparse, os, re, subprocess, tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'DeepShadows': '332411b9cabcbe2bf5077b9efad8d78b97baeeb4c73a201b01ed003048f31204',
    'LiWu': '3da1b4df27c83724a5753eccb0236dd2b22cca500913d712fe767c230f8418b4',
    'LiWuExamples': 'c610cdceabbaa2cd53cd74fecd14aef8ac8a6b77756b8790db7591faa079617d',
}
EXPECTED_DEFS = {
    'DeepShadows': {'Deep.explicit_shadow_maximum', 'Deep.all_extremizers', 'Deep.shadow_bound'},
    'LiWu': {'LiWu.exact_g','LiWu.best_iff'},
    'LiWuExamples': {'LiWu.of_candidates'} | {'LiWu.example'+str(n) for n in [9,10,11,22,27]},
}

def source(module, where):
    path = where if module=='DeepShadows' else HERE/(module+'.lean')
    content = path.read_bytes()
    # Accept conversion to CRLF by checkouts on Windows, preserving indentation.
    normalized = content.replace(b'\r\n',b'\n')
    digest = sha256(normalized).hexdigest()
    if digest != EXPECTED[module]:
        raise RuntimeError(f"Unexpected SHA-256 for {path.name} after LF normalization: {digest}")
    print(f"SHA256 (LF)  {digest}  {module}.lean",flush=True)
    return normalized

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', type=Path, default=HERE/'DeepShadows.lean',
                    help='path to the original DeepShadows.lean if not next to this script')
    args=ap.parse_args()
    files={mod:source(mod,args.source) for mod in EXPECTED}
    # lake env may return relative Lean search paths. Resolve before changing cwd.
    libs=[str(Path(d).resolve()) for d in os.environ.get('LEAN_PATH','').split(os.pathsep) if d]
    with tempfile.TemporaryDirectory(prefix='verify_',dir=HERE) as td:
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([td]+libs), LEAN_NUM_THREADS='1')
        def run(*cmd):
            print('+',' '.join(cmd),flush=True)
            p=subprocess.run(cmd,env=env,cwd=td,encoding='utf-8',stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
            print(p.stdout.strip(),flush=True)
            p.check_returncode()
            return p.stdout
        if 'version 4.36.0,' not in run('lean','--version'):
            raise RuntimeError("Please use Lean 4.36.0")
        for mod,raw in files.items():
            (Path(td)/(mod+'.lean')).write_bytes(raw)
            text=run('lean','-j1','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean')
            axioms=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",text)
            if not EXPECTED_DEFS[mod] <= {n for n,_ in axioms}:
                raise RuntimeError("Missing axiom report for "+mod)
            for name,line in axioms:
                if not set(line.split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
                    raise RuntimeError("Unexpected axiom dependencies for "+name)
            if 'replaying '+mod not in run('leanchecker','-v',mod):
                raise RuntimeError("Replay did not identify "+mod)
    print('PASS: three modules compiled and replayed. All printed axiom lists checked.',flush=True)

if __name__=='__main__':
    main()
