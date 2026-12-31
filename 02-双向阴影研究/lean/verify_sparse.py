"""Compile and replay the sparse-observation modules and their prerequisites. Run under "lake env python".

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
    'SparseMean': '91733a1926b2bcfe4747ca65a5da3ce46ab9e72ce51e85173bf03ad5650e6497',
    'SparsePin': 'cdbf5a19564eb495d915c53b2281554e9df80c34b655a02d66c60736da944b03',
    'SparseArray': 'c127c1109b64be51df554acaaca1ba2e22334f6c96a07a2fa17462655ad9e7ab',
    'SparseWitness': '3645b143a6f27de20cd4aa4012abe982f89167117736397fd4dc6431eb785acf',
    'SparseReduce': '13a0e3fd1bc85c75cdc21e11e22b2f432fcc24760f27949592366141c0ef1a95',
}
EXPECTED_DEFS = {
    'DeepShadows': {'Deep.explicit_shadow_maximum', 'Deep.all_extremizers', 'Deep.shadow_bound'},
    'MixedLift': {'Mixed.gamma_iff','Mixed.gamma_paths','Mixed.no_reflected_pair','Mixed.sampled_monInt','Mixed.gamma_lift_iff','Mixed.realized','Mixed.template_count','Mixed.template_gamma_count','Mixed.bound_iff','Mixed.counterexample_transfer','Mixed.necessary','Mixed.gamma_template','Mixed.mixed_binomial'},
    'MixedSplice': {'Mixed.Splice.exchange_twice','Mixed.Splice.preserves','Mixed.Splice.exchange_order','Mixed.Splice.ordered_counts','Mixed.Splice.stratum_order'},
    'MixedLow': {'Mixed.Low.kernel','Mixed.Low.initial_mem','Mixed.Low.update','Mixed.Low.uniform_arrays'},
    'MixedShift': {'Mixed.Compression.meets_shift','Mixed.Compression.gamma_shift','Mixed.Compression.shift_all'},
    'MixedReduction': {'Mixed.expected','Mixed.sufficient','Mixed.family_iff_signs','Mixed.paper_iff_signs'},
    'SparseMean': {'Mixed.Sparse.deck_exists','Mixed.Sparse.compare_decks','Mixed.Sparse.reflect_deck'},
    'SparsePin': {'Mixed.Sparse.pin_test','Mixed.Sparse.pin_order','Mixed.Sparse.unpinned','Mixed.Sparse.reflected_order'},
    'SparseArray': {'Mixed.Sparse.tower','Mixed.Sparse.advance','Mixed.Sparse.step','Mixed.Sparse.uniform_arrays'},
    'SparseWitness': {'Mixed.Sparse.witness_meets','Mixed.Sparse.shift_all','Mixed.Sparse.lift_witness','Mixed.Sparse.rule_monInt'},
    'SparseReduce': {'Mixed.Sparse.expected','Mixed.Sparse.sufficient','Mixed.Sparse.family_iff_signs','Mixed.Sparse.family_iff_unrestricted'},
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
