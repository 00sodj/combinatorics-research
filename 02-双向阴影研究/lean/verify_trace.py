"""Compile and replay the sharp deficit theorem for two intersecting traces. Run under "lake env python".

No network or third-party Python packages are needed by this driver.
The Lean environment must provide the matching Mathlib build.
"""
from pathlib import Path
from hashlib import sha256
import os, re, subprocess, tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'TraceBounds': '88f03831d33f5167ea4f417e5dac8beed9633b7333c9a44e964e73f84655b7e9',
    'TraceLayer': 'd57941d189e429d1f08d46211c0293b664236de08262d116e6b879743a8acfff',
    'TraceCount': '8d243b8ede0cd4b222c951cbcd80b680559d2e770ef41543f691b530cac137cf',
    'TraceConstruction': 'd9d4af688294289f1b74e48e9d993434cdc1244278fae0be34d56a369307a0ea',
    'TraceOpt': '17b5dc67197dd427d1a1297d7880e2c90c91b4262bc8e97ee4fd62c97ee78eba',
    'TraceDeficit': '5f50981ff3075708aa7802c6603ca1cd36ccc315026471cce3736d79378b7844',
}
EXPECTED_DEFS = {
    'TraceBounds': {
        'TwoTraces.card_cone', 'TwoTraces.projection_cap', 'TwoTraces.score_diff',
    },
    'TraceLayer': {
        'TwoTraces.layer_opt',
    },
    'TraceCount': {
        'TwoTraces.total',
    },
    'TraceConstruction': {
        'TwoTraces.best_meets', 'TwoTraces.best_amount',
    },
    'TraceOpt': {
        'TwoTraces.best_card', 'TwoTraces.optimal_unique', 'TwoTraces.exact_maximum',
    },
    'TraceDeficit': {
        'TwoTraces.full_count', 'TwoTraces.best_plus_loss', 'TwoTraces.exact_deficit',
        'TwoTraces.loss_one', 'TwoTraces.loss_step', 'TwoTraces.loss_lower',
        'TwoTraces.sharp_threshold', 'TwoTraces.below_threshold', 'TwoTraces.depth_attained',
        'TwoTraces.threshold_attained', 'TwoTraces.singleton_side', 'TwoTraces.majority_size',
        'TwoTraces.majority_unique', 'TwoTraces.unique_exception', 'TwoTraces.numerical_example',
    },
}

def source(module):
    path = HERE/(module+'.lean')
    content = path.read_bytes()
    # Accept conversion to CRLF by checkouts on Windows, preserving indentation.
    normalized = content.replace(b'\r\n',b'\n')
    digest = sha256(normalized).hexdigest()
    if digest != EXPECTED[module]:
        raise RuntimeError(f"Unexpected SHA-256 for {path.name} after LF normalization: {digest}")
    print(f"SHA256 (LF)  {digest}  {module}.lean",flush=True)
    return normalized

def main():
    files={mod:source(mod) for mod in EXPECTED}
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
            if len(axioms) != len(EXPECTED_DEFS[mod]) or EXPECTED_DEFS[mod] != {n for n,_ in axioms}:
                raise RuntimeError("Missing axiom report for "+mod)
            for name,line in axioms:
                if not set(line.split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
                    raise RuntimeError("Unexpected axiom dependencies for "+name)
            if 'replaying '+mod not in run('leanchecker','-v',mod):
                raise RuntimeError("Replay did not identify "+mod)
    print('PASS: all modules compiled and replayed. All printed axiom lists checked.',flush=True)

if __name__=='__main__':
    main()
