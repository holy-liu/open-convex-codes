"""Audit the distribution and rebuild the extension in a temporary directory."""
from pathlib import Path
import hashlib, os, re, subprocess, sys, tempfile, zipfile, ast, io, shutil

ROOT = Path(__file__).resolve().parent
GEN = "98b19a759258e3ea732b78891ba5051c451f4510dd5b7784e5f4816f15dee5c9"
UNI = "99e3e28d684cbbc50bea6bb1499230d56c753ec2349eca31250187ba31d8659a"
MODULES = ["WatchedBoard", "ExteriorRead", "VisitingChart", "ConstantClass",
           "FixedObstruction", "QueryBoundary", "PrefixShift", "Interleaved"]
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def require(cond, message):
    if not cond:
        raise RuntimeError(str(message))

def read(path):
    return path.read_text(encoding="utf-8-sig")

def audit(d):
    n = 0
    for mod in MODULES:
        src = read(d/(mod+".lean"))
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",src),mod)
        log = read(d/(mod+".log"))
        require(read(d/(mod+".replay")).strip() == "replaying "+mod,mod+" replay")
        require(not re.search(r"sorryAx|error:|warning:",log),mod+" diagnostics")
        names = re.findall(r"^#print axioms (\S+)",src,re.M)
        reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M)
        require(names and [s.rsplit(".",1)[-1] for s,_ in reports]==names,(mod,names, reports))
        for key, deps in reports:
            require(set(deps.split(", ")) <= {"propext","Classical.choice","Quot.sound"},key)
        n += len(names)
    print(f"{len(MODULES)} replay logs and {n} dependency reports passed the audit.")

def unpack(data,expected,folder):
    require(digest(data)==expected,"Wrong dependency archive")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        require(z.testzip() is None,"Damaged dependency archive")
        index = {Path(name).name:name for name in z.namelist()}
        script = ast.parse(z.read(index["verify.py"]).decode("utf-8-sig"))
        modules = next(ast.literal_eval(s.value) for s in script.body if
            isinstance(s,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="MODULES" for t in s.targets))
        for mod in modules:
            (folder/(mod+".lean")).write_bytes(z.read(index[mod+".lean"]))
        return modules,z.read(index["UniformSpectrum.zip"]) if "UniformSpectrum.zip" in index else None

def main():
    for line in read(ROOT/"SHA256SUMS").splitlines():
        want,name = line.split("  ",1)
        require(digest((ROOT/name).read_bytes())==want,name)
    audit(ROOT)
    with tempfile.TemporaryDirectory(prefix="neural-stop-") as td:
        d = Path(td)
        gen,base = unpack((ROOT/"Generator.zip").read_bytes(),GEN,d)
        uni,_ = unpack(base,UNI,d)
        require(len(uni)==174 and len(gen)==12,"Wrong module list")
        for mod in MODULES:
            name = mod+".lean"
            (d/name).write_bytes((ROOT/name).read_bytes())
        # Compile just the transitive closure of the eight extension modules.
        order,seen = [],set()
        def visit(mod):
            if mod in seen or mod.split(".")[0] in {"Mathlib","Lean","Batteries","Std","Init"}:
                return
            require(mod in uni+gen+MODULES,"Missing import "+mod)
            seen.add(mod)
            src = read(d/(mod+".lean"))
            for dep in re.findall(r"^import\s+(\S+)",src,re.M):
                visit(dep)
            order.append(mod)
        for m in MODULES:
            visit(m)
        print(f"Base archives match. Build plan includes {len(order)} modules.")
        if "--hashes-only" in sys.argv:
            return
        require("4.33.1" in subprocess.check_output(["lean","--version"],text=True),"Lean version")
        lib=ROOT/".lake"/"packages"/"mathlib"
        if (lib/".git").exists():
            rev=subprocess.check_output(["git","-C",str(lib),"rev-parse","HEAD"],text=True).strip()
            require(rev==MATHLIB,"Mathlib revision")
        env = os.environ.copy()
        paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
        env["LEAN_PATH"]=os.pathsep.join([td]+[p for p in paths if Path(p)!=ROOT])
        def run(cmd,log):
            with (d/log).open("wb") as out:
                r=subprocess.run(cmd,cwd=d,env=env,stdout=out,stderr=subprocess.STDOUT)
            if r.returncode:
                raise RuntimeError(str(cmd)+"\n"+read(d/log)[:4000])
        for m in order:
            print("Checking",m,flush=True)
            run(["lean","-j4","-DwarningAsError=true","-o",m+".olean",m+".lean"],m+".log")
            if m in MODULES or "--replay-base" in sys.argv:
                run(["leanchecker","--verbose",m],m+".replay")
        audit(d)
        shutil.copyfile(ROOT/"ProbeDemo.lean", d/"ProbeDemo.lean")
        run(["lean","-DwarningAsError=true","--run","ProbeDemo.lean","demo"],"ProbeDemo.log")
        require(read(d/"ProbeDemo.log")==read(ROOT/"ProbeDemo.log"),"Demo mismatch")
        if "--keep" in sys.argv:
            lib=ROOT/".lake"/"build"/"lib"/"lean"
            lib.mkdir(parents=True,exist_ok=True)
            for m in order:
                shutil.copyfile(d/(m+".olean"),lib/(m+".olean"))
        print("Fresh build and checks passed.")

if __name__=="__main__":
    main()
