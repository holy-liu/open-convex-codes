"""Rebuild the included sources and replay their declarations with leanchecker."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
PREREQUISITES = ("Three","Hierarchy","SimplexFixedPoint","Cover","Tables","Complete",
                 "Statements","Stabilization","Locality","Compiler")
EARLIER = ("EffectiveUpper","BinaryExtension","TrackedTape","MultipleRows",
       "EffectiveBoard","OrbitRead","SingleLabel","GeometricTracks")
PREREQUISITES += EARLIER
PREVIOUS = ('CrossReadout', 'FullImage', 'ExactRequest', 'LastTest', 'Graft', 'RigidRead', 'Seven', 'TransferCE', 'DenseOrbit')

PREREQUISITES += PREVIOUS
NEW = ('RationalSetup', 'FieldProgram', 'WordCompiler', 'ArithmeticBridge', 'BallCompiler', 'OpenLabels', 'SliceField', 'NormalizedRead', 'FiniteSigns')

def verify_hashes():
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        wanted, path = line.split("  ",1)
        actual = hashlib.sha256((ROOT/path).read_bytes()).hexdigest()
        if actual != wanted:
            raise ValueError("Modified or incomplete file " + path)
    print("Source and log checksums match.", flush=True)

def main():
    verify_hashes()
    if "--hashes-only" in sys.argv:
        return
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join((str(ROOT),env.get("LEAN_PATH","")))
    def run(*args):
        print("+",*args,flush=True)
        subprocess.run(args,cwd=ROOT,env=env,check=True)
    run("lean","--version")
    for m in PREREQUISITES+NEW:
        run("lean","-j3","-DwarningAsError=true","-o",m+".olean",m+".lean")
    run("lean","-j3","-DwarningAsError=true","ReviewArithmetic.lean")
    if "--compile-only" not in sys.argv:
        for m in PREREQUISITES+NEW:
            run("leanchecker","--verbose",m)
if __name__=="__main__":
    main()
