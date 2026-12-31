"""Compile and replay the prescribed-block modules and their prerequisites. Run under "lake env python".

No network or third-party Python packages are needed by this driver.
The Lean environment must provide the matching Mathlib build.
"""
from pathlib import Path
from hashlib import sha256
import argparse, os, re, subprocess, tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'DeepShadows': '332411b9cabcbe2bf5077b9efad8d78b97baeeb4c73a201b01ed003048f31204',
    'MixedLift': '1fd6aa55d5e94c6d21ff0b809bff64ee2055d2456ce6883185f40951efc068e7',
    'MixedSplice': '64f008f2b5aec1a39fde28d2ac6a5d5e9e74fbbc2dcc6553902cb8ae39161a00',
    'MixedLow': '80eb99b4f948d2a1053a768fb565ca93a9190e9dc8c20b5984722215aa2e3420',
    'MixedShift': '697027b94cb2e855c0eefc13aee5ea11650774422d43ee669386bb798617e691',
    'MixedReduction': '9848fe794800742ebdc19964087c603d95cee03e41d0d4b879b63024eb8ac1a6',
    'PivotArith': 'e5070dde3d21cb5c651a18982cc29cb9f5556ff41f8415970a6fa6a93cf047a3',
    'PivotEndpoint': '97965fa25fe49922961aec8076a6e58ed61c79de88a7632879a08ce59f8d41d2',
    'PivotPatterns': '45c51cae4bdf210dd95f6dfe0f4af190686fbc15ab67b5c67c5b50bfe6885960',
    'PivotGroup': '4331cb2a0c8eb1315821f3b6500c825566885189a303bfe0caee1e9fad65aadb',
    'PivotCenter': '20b1e2eda7d4b0230f7590c8350bb8e3fb6debf68aad208416b9d68401e083ba',
    'PivotFamily': '5577401912095d9a87d0e44f3513990332e0fd9a90716e31e16be50422bcaa6c',
    'PivotWitness': 'd4fedb8df5981390e5e4dfb2573cd035014b07ffdd10dd7bd0dd5bdd9fb25835',
    'PivotMain': 'f30e812332417fad3a38363bbc960dd1db7c79733037fd75016e2d3e6de36e4e',
}
EXPECTED_DEFS = {
    'DeepShadows': {'Deep.explicit_shadow_maximum', 'Deep.all_extremizers', 'Deep.shadow_bound'},
    'MixedLift': {'Mixed.gamma_iff','Mixed.gamma_paths','Mixed.no_reflected_pair','Mixed.sampled_monInt','Mixed.gamma_lift_iff','Mixed.realized','Mixed.template_count','Mixed.template_gamma_count','Mixed.bound_iff','Mixed.counterexample_transfer','Mixed.necessary','Mixed.gamma_template','Mixed.mixed_binomial'},
    'MixedSplice': {'Mixed.Splice.exchange_twice','Mixed.Splice.preserves','Mixed.Splice.exchange_order','Mixed.Splice.ordered_counts','Mixed.Splice.stratum_order'},
    'MixedLow': {'Mixed.Low.kernel','Mixed.Low.initial_mem','Mixed.Low.update','Mixed.Low.uniform_arrays'},
    'MixedShift': {'Mixed.Compression.meets_shift','Mixed.Compression.gamma_shift','Mixed.Compression.shift_all'},
    'MixedReduction': {'Mixed.expected','Mixed.sufficient','Mixed.family_iff_signs','Mixed.paper_iff_signs'},
    'PivotArith': {'Mixed.Pivot.V_mono','Mixed.Pivot.ratio_antitone','Mixed.Pivot.V_self'},
    'PivotEndpoint': {'Mixed.Pivot.gain_two','Mixed.Pivot.loss_two'},
    'PivotPatterns': {'Mixed.Pivot.D_local','Mixed.Pivot.B_local','Mixed.Pivot.gap_split'},
    'PivotGroup': {'Mixed.Pivot.low_bound','Mixed.Pivot.sharp_bound'},
    'PivotCenter': {'Mixed.Pivot.center_gain','Mixed.Pivot.sign_ratio'},
    'PivotFamily': {'Mixed.Pivot.shift_keep','Mixed.Pivot.expected_strong','Mixed.Pivot.family_bound'},
    'PivotWitness': {'Mixed.Pivot.sharp_witness'},
    'PivotMain': {'Mixed.Pivot.pivot_relative','Mixed.Pivot.pivot_affine','Mixed.Pivot.pivot_witness','Mixed.Pivot.pivot_optimal'},
}

def source(module, where, mixed):
    base = mixed if module.startswith('Mixed') else HERE
    path = where if module=='DeepShadows' else base/(module+'.lean')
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
    ap.add_argument('--mixed-dir', type=Path, default=HERE,
                    help='directory containing the five Mixed*.lean sources')
    args=ap.parse_args()
    files={mod:source(mod,args.source,args.mixed_dir) for mod in EXPECTED}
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
    print('PASS: all modules compiled and replayed. All printed axiom lists checked.',flush=True)

if __name__=='__main__':
    main()
