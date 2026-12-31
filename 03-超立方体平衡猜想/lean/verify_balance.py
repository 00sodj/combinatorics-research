"""Compile and replay sequential sorting and its two entropy comparisons. Run under "lake env python".

No network or third-party Python packages are needed by this driver.
The Lean environment must provide the matching Mathlib build.
"""
from pathlib import Path
from hashlib import sha256
import os, re, subprocess, tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'BalanceLaw': 'b28846d4eae1c77aaee4c11015d46c09b03ac8cfd8fd62728f41e2ee2d7a668c',
    'BalanceStep': '4772f892be438524175bac4e2bcc05b532d94962afcfed1b9f58530b33024cc2',
    'BalanceSort': '34b721c9baa6c4312b595d24a149c075e5530133523ede1dffb9c007558e1082',
    'BalanceHardCore': '4ea17ee29dcd60ca35b42ea63ab0eaf52004f6ee35091b50d4fcf79b2c61bea4',
    'BalanceGain': '42cbf4198d843f4ee46974add36122c39940c95150782a9140892a145b04778b',
    'BalanceMarginal': '90edce0316d60b9453c5f0e7b04d640a772bdfeb3cd179552f74145558370cb0',
    'BalanceClear': '59346afcc60fd6304845a33f3c9ac8b56e0805727fa2e927f2dda8c21e2f8293',
}
EXPECTED_DEFS = {
    'BalanceLaw': {
        'Balance.Law.entropy_expand',
        'Balance.Law.entropy_le_cross',
        'Balance.Law.entropy_coarsen',
    },
    'BalanceStep': {
        'Balance.common_entropy',
        'Balance.step_fst',
        'Balance.step_snd',
        'Balance.entropy_step',
        'Balance.step_mass',
        'Balance.step_left',
        'Balance.step_right',
    },
    'BalanceSort': {
        'Balance.ordered_properties',
        'Balance.sorting_entropy',
    },
    'BalanceHardCore': {
        'Balance.mix_independent',
        'Balance.mix_supported',
        'Balance.mean_count_mix',
        'Balance.free_sort',
        'Balance.hard_core_sort',
    },
    'BalanceGain': {
        'Balance.point_gain',
        'Balance.availability_gain',
        'Balance.mean_gain',
        'Balance.gain_bound',
    },
    'BalanceMarginal': {
        'Balance.Law.div_fst',
        'Balance.marginal_gibbs',
        'Balance.one_side_sort',
    },
    'BalanceClear': {
        'Balance.Law.div_map',
        'Balance.clear_one',
        'Balance.clear_independent',
        'Balance.clear_cost',
        'Balance.clear_and_sort',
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
