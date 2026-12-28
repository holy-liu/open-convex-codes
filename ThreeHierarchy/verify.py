"""Run from the directory containing Statements.lean, under lake env."""
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ("Three", "Hierarchy", "SimplexFixedPoint", "Cover", "Tables",
           "Complete", "Statements")

def check():
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(ROOT), env.get("LEAN_PATH", "")])
    def run(*args):
        print("+", *args, flush=True)
        subprocess.run(args, env=env, cwd=ROOT, check=True)

    run("lean", "--version")
    for module in MODULES:
        run("lean", "-j3", "-DwarningAsError=true", "-o", module + ".olean",
            module + ".lean")
    if "--compile-only" not in sys.argv:
        for module in MODULES:
            run("leanchecker", "--verbose", module)

if __name__ == "__main__":
    check()
