"""Compile and replay the finite interval allocation lemma. Run under "lake env python".

No network or third-party Python packages are needed by this driver.
The Lean environment must provide the matching Mathlib build.
"""
from pathlib import Path
from hashlib import sha256
import os, re, subprocess, tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'IntervalProducts': 'f7038fcd114927dfd96f0a8047574628951827579b32af4a7f02906aaeedf5df',
    'IntervalSlack': '8eb4e6d7cab350cb19722797a0da0933725dd98fd0edb316b38695d8237dc674',
    'IntervalLaw': '9c02ec3049ea27cde8d1d1322c296009c5d8aa6ae58233e93d570dab3b174a70',
    'IntervalEvents': '52211ee7000e622aacb5feaf76b31156d1d4cdd8b1230344a5ab28d13a29d6ab',
    'IntervalLists': 'ca64825b0ce0edde55c47ca2161757ac2bfe43694e31625b4e1b705792377e3f',
    'IntervalAllocation': 'b790222704c6b45327773d247089ae64ade13e00c4e35841b4798b701081c750',
}
EXPECTED_DEFS = {
    'IntervalProducts': {'FixedSpacing.sum_small','FixedSpacing.Y_lower','FixedSpacing.gap_core'},
    'IntervalSlack': {'FixedSpacing.deficit_lower','FixedSpacing.disjoint_cost'},
    'IntervalLaw': {'FixedSpacing.joint_bound','FixedSpacing.half_bound','FixedSpacing.local_event'},
    'IntervalEvents': {'FixedSpacing.first_bound','FixedSpacing.second_bound','FixedSpacing.success_bound','FixedSpacing.second_order'},
    'IntervalLists': {'FixedSpacing.pair_joint','FixedSpacing.mass_estimates','FixedSpacing.list_bound'},
    'IntervalAllocation': {'FixedSpacing.allocate','FixedSpacing.interval_allocation'},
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
            if EXPECTED_DEFS[mod] != {n for n,_ in axioms}:
                raise RuntimeError("Missing axiom report for "+mod)
            for name,line in axioms:
                if not set(line.split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
                    raise RuntimeError("Unexpected axiom dependencies for "+name)
            if 'replaying '+mod not in run('leanchecker','-v',mod):
                raise RuntimeError("Replay did not identify "+mod)
    print('PASS: all modules compiled and replayed. All printed axiom lists checked.',flush=True)

if __name__=='__main__':
    main()
