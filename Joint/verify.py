"""Verify the proof bundle using only its source files and pinned dependencies."""
from pathlib import Path
import ast, hashlib, io, os, re, shutil, subprocess, sys, tempfile, zipfile

ROOT = Path(__file__).resolve().parent
GEN = "98b19a759258e3ea732b78891ba5051c451f4510dd5b7784e5f4816f15dee5c9"
UNI = "99e3e28d684cbbc50bea6bb1499230d56c753ec2349eca31250187ba31d8659a"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = [
  "RelayBoard",
  "RelayLayout",
  "RelayFinite",
  "RelayShift",
  "RelayInsert",
  "RelayRealise",
  "RelayPalette",
  "RelayProgression",
  "RelayCover",
  "RelayObservation",
  "ActiveStrip",
  "ProjectionBounds",
  "ProjectionPairs",
  "PanelTest",
  "JointWitness",
  "JointExterior",
  "JointProgram",
  "RayCore",
  "RayReport",
  "RayDecision",
  "JointStopping",
  "EffectiveExterior",
  "SheetOrbit",
  "SheetRigidity",
  "RelayReadout",
  "RelayInterior",
  "JointGenerator",
  "JointSpectrum",
  "WordGuards",
  "DelayedMock",
  "LiftSegment",
  "AtlasCheck",
  "GuardedOrbit",
  "GuardedRigidity",
  "IdleAtlas",
  "RawReadout",
  "RawSpectrum",
  "PrefixLanguage",
  "ForcedArithmetic",
  "ForcedComputation",
  "PrefixExclusion",
  "ExactComputation",
  "PrefixPorts",
  "CoordinateRegister",
  "RegisterUnique",
  "PrefixTiles",
  "CoherentTable",
  "LockedTiling",
  "ExplicitAxes",
  "ThresholdLock",
  "PrefixBridge",
  "VisibleEvaluation",
  "OrbitSequence",
  "GeometricRoutes",
  "ExplicitReadout",
  "ExplicitAtlas",
  "PhysicalLabels",
  "ExplicitSpectrum",
  "SignTree",
  "ExecutableQuery",
  "ExecutableSigns",
  "ExecutableProjection",
  "ExecutableRay",
  "ArithmeticTerms",
  "ArithmeticTests",
  "LazySweep",
  "RationalWitness",
  "ConcreteStencil",
  "SuccessivePivots",
  "ChartSearch",
  "JointPatterns",
  "RadixDirections",
  "PerturbedChart",
  "ConcreteCalibration",
  "PanelLanguage",
  "FaceTransport",
  "FaceRenderer",
  "LabelCatalogue",
  "SparseLayer",
  "ParallelPaint",
  "LegalTemplates",
  "NumericalBoard",
  "NumericalTiles",
  "ExecutableBoard",
  "VariablePadding",
  "ExactGeneration",
  "OrderedSweep",
  "OrderedLabels",
  "CheckedScan",
  "ComputableCompiler",
  "QuietPrograms",
  "UniformStage",
  "CompactCompiler",
  "PrefixGeometry",
  "NineClasses",
  "SmallCore",
  "SearchCertificates",
  "ProperInput",
  "EveryPresentation",
  "ReduceIncidence",
  "PreserveIncidence",
  "SemanticGrowth",
  "NormalCompiler",
  "SeparateNames",
  "CompareBooks",
  "UniformEscape",
  "UniformSwitch",
  "UniversalGrowth",
  "BoundedField",
  "PrimitiveRows",
  "PrimitiveScan",
  "PrimitiveCompiler",
  "PrimitiveInterfaces",
  "PrescribedGrowth",
  "SlotWindow",
  "IdentityBlock",
  "SlotGrowth",
  "RecoverableCompiler",
  "OrbitRecognition",
  "IncreasingIndices",
  "PairClassification",
  "GeometricFamily",
  "VariableTests",
  "PrimitiveWords",
  "PositiveReduction",
  "PrimitivePair",
  "RecognitionMode",
  "CodeCanonical",
  "AlternatingChain",
  "InvertRecognition",
  "CoherentRecognition",
  "RecognitionIso",
  "QuietInsertions",
  "SweepLimits",
  "SweepInsertions",
  "DoubleLimit",
  "MovingRoof",
  "RoofSignals",
  "RoofCutoff",
  "SafeSeeds",
  "LimitPixels",
  "StationaryPixels",
  "MovingImage",
  "RoofAtlas",
  "RoofReadout",
  "EvenMarks",
  "FiniteCopies",
  "EvenCompiler",
  "CodeBuilder",
  "ColumnReader",
  "ColumnPrefixes",
  "UnionCompiler",
  "PrimitiveMotion",
  "PrimitiveUnion",
  "BallNets",
  "BallMargins",
  "BallGrid",
  "BallRounds",
  "BallDistances",
  "BallChecks",
  "BallPrefixes",
  "BallEnumeration",
  "BallSearch",
  "BallSchedule",
  "SpectrumIndex",
  "DistinctUnion",
  "SpectrumIso",
  "FiniteOracle",
  "OracleTests",
  "BaireTree",
  "OracleComparison",
  "OracleBarrier",
  "BarrierLimit",
  "SplittingMap",
  "LimitBranches",
  "WitnessColumns",
  "BinaryEnvelope",
  "SpectrumReduction",
  "SpectrumCompleteness",
  "SpectrumBoundary",
  "SpectrumUniversal",
  "PlaneField",
  "PlaneDecision",
  "PlaneCode",
  "SweepAxis",
  "SweepStrip",
  "SweepOrder",
  "SweepLines",
  "SweepPlane",
  "PlaneComparison",
  "SweepSlices",
  "ExpCharge",
  "ExpRaise",
  "ExpCorners",
  "ExpTransfer",
  "ExpFinal",
  "ExpLower",
  "ExpSandwich",
  "ExpTotal",
  "ExpSharp",
  "ClosedAxis",
  "ClosedWalls",
  "ClosedTotal",
  "ClosedOrder",
  "FourCount",
  "FourBound",
  "WidthCharge",
  "WidthRows",
  "WidthGrid",
  "WidthDepth",
  "RestoreData",
  "RestoreLines",
  "RestoreBands",
  "RestoreGrid",
  "RestoreBound",
  "OutletRoute",
  "OutletVolume",
  "OutletMax",
  "OutletLocal",
  "OutletShift",
  "OutletMeet",
  "OutletCuts",
  "OutletPins",
  "OutletRooms",
  "OutletGuide",
  "OutletPair",
  "OutletStart",
  "OutletProfile",
  "OutletBlend",
  "OutletOutput",
  "OutletContact",
  "OutletSides",
  "OutletModel",
  "OutletBudget",
  "OutletBound",
  "TraceSend",
  "TraceMass",
  "TraceMeet",
  "TraceShift",
  "TracePair",
  "TraceOutput",
  "TraceModel",
  "TraceBudget",
  "TraceBound",
  "ReachRestrict",
  "ReachCount",
  "ReachWords",
  "ReachStart",
  "ReachModel",
  "ReachBudget",
  "ReachScale",
  "ReachBound",
  "ColumnWords",
  "ColumnLift",
  "ColumnTransfer",
  "ColumnGeometry",
  "ColumnCount",
  "ColumnPair",
  "ColumnModel",
  "ColumnBudget",
  "ColumnBound",
  "FlankCuts",
  "FlankLift",
  "FlankTransfer",
  "FlankRead",
  "FlankLand",
  "FlankMail",
  "FlankPrice",
  "FlankRoutes",
  "FlankVolume",
  "FlankCount",
  "FlankModel",
  "FlankBudget",
  "FlankBound"
]
DEMOS = {"TestRays":[],"TestTerms":[],"ProbeBoard":["demo"],"QuickCode":["demo"],"FullCode":["demo"]}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8-sig")


def audit(d):
    reports, lines = 0, 0
    for mod in MODULES:
        src = read(d / (mod + ".lean"))
        lines += len(src.splitlines())
        # This is a distribution sanity check. Lean checks the proofs.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code), mod)
        log = read(d / (mod + ".log"))
        replay = read(d / (mod + ".replay")).strip()
        require(replay == "replaying " + mod, mod + " replay")
        require(not re.search("sorryAx|error:|warning:", log), mod + " diagnostics")
        names = re.findall(r"^#print axioms (\S+)", code, re.M)
        entries = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.M)
        require(len(names) == len(entries), (mod, names, entries))
        for query, (name, axioms) in zip(names, entries):
            require(name == query or name.endswith("." + query), (mod, query, name))
            require(not axioms or set(axioms.split(", ")) <= ALLOWED, (mod, name, axioms))
        require(names or mod in {"RayCore"}, mod + " missing report")
        reports += len(names)
    print(f"{len(MODULES)} proof modules, {lines} lines, {reports} axiom reports, all replay logs present.")


def unpack(data, expected, d):
    require(digest(data) == expected, "Unexpected dependency archive")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        require(z.testzip() is None, "Damaged dependency archive")
        index = {Path(name).name: name for name in z.namelist()}
        script = ast.parse(z.read(index["verify.py"]).decode("utf-8-sig"))
        modules = next(ast.literal_eval(s.value) for s in script.body if
                       isinstance(s, ast.Assign) and any(isinstance(t, ast.Name)
                       and t.id == "MODULES" for t in s.targets))
        for m in modules:
            require(re.fullmatch(r"[A-Za-z0-9_]+", m), m)
            name = m + ".lean"
            require(not (d / name).exists(), "Duplicate dependency " + m)
            (d / name).write_bytes(z.read(index[name]))
        more = z.read(index["UniformSpectrum.zip"]) if "UniformSpectrum.zip" in index else None
        return modules, more


def plan(d):
    gen, base = unpack((ROOT / "Generator.zip").read_bytes(), GEN, d)
    uni, _ = unpack(base, UNI, d)
    pool = uni + gen + MODULES
    require(len(set(pool)) == len(pool), "Module name collision")
    for m in MODULES:
        name = m + ".lean"
        (d / name).write_bytes((ROOT / name).read_bytes())
    order, seen, active = [], set(), set()

    def visit(m):
        if m in seen or m.split(".")[0] in {"Mathlib", "Lean", "Batteries", "Std", "Init"}:
            return
        require(m in pool, "Missing module " + m)
        require(m not in active, "Cycle at " + m)
        active.add(m)
        for dep in re.findall(r"^import\s+(\S+)", read(d / (m + ".lean")), re.M):
            visit(dep)
        order.append(m)
        seen.add(m)
        active.remove(m)

    for m in MODULES:
        visit(m)
    print(f"Both dependency pins match. Fresh build plan contains {len(order)} modules.")
    return order


def check_project_replay(path, order):
    lines = read(path).splitlines()
    verified = [line.split() for line in lines[:-1] if line.startswith("verified ")]
    excluded = [line for line in lines[:-1] if line.startswith("excluded ")]
    require([row[1] for row in verified] == order, "Project replay order")
    require(len(verified) + len(excluded) == len(lines) - 1, "Replay diagnostics")
    require(all(line.endswith("._unsafe_rec") for line in excluded), "Unexpected exclusions")
    safe = sum(int(row[2]) for row in verified)
    skip = sum(int(row[3]) for row in verified)
    require(skip == len(excluded), "Incomplete exclusion log")
    expected = f"verified {len(order)} modules, {safe} safe entries, {skip} unsafe or partial entries"
    require(lines[-1] == expected, "Project replay summary")
    print(path.name, expected)


def build(d, order):
    require("4.33.1" in subprocess.check_output(["lean", "--version"], text=True), "Lean version")
    lib = ROOT / ".lake" / "packages" / "mathlib"
    if (lib / ".git").exists():
        rev = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True)
        require(rev.strip() == MATHLIB, "Mathlib revision")
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    own = {ROOT, ROOT / ".lake" / "build" / "lib" / "lean"}
    env["LEAN_PATH"] = os.pathsep.join([str(d)] + [p for p in paths if Path(p) not in own])
    env["LEAN_NUM_THREADS"] = "1"

    def run(cmd, log):
        with (d / log).open("wb") as out:
            r = subprocess.run(cmd, cwd=d, env=env, stdout=out, stderr=subprocess.STDOUT)
        if r.returncode:
            raise RuntimeError(str(cmd) + "\n" + read(d / log)[:4000])

    quick = "--quick" in sys.argv
    if quick:
        order = ["RunCore", "QuietPrograms", "SmallCore"]
        for m in order:
            require((d / (m + ".lean")).is_file(), m + " absent from plan")

    for i, m in enumerate(order, 1):
        print(f"[{i}/{len(order)}] {m}", flush=True)
        run(["lean", "-j1", "-DwarningAsError=true", "-o", m + ".olean", m + ".lean"], m + ".log")
        if not quick and (m in MODULES or "--replay-base" in sys.argv):
            run(["leanchecker", "--verbose", m], m + ".replay")
            require(read(d / (m + ".replay")).strip() == "replaying " + m, m)
    if not quick:
        audit(d)
        if "--project-replay" in sys.argv:
            shutil.copyfile(ROOT / "ReplayProject.lean", d / "ReplayProject.lean")
            run(["lean", "-j1", "-DwarningAsError=true", "--run", "ReplayProject.lean"] + order,
                "ProjectReplay.log")
            check_project_replay(d / "ProjectReplay.log", order)
    demos = {"QuickCode": DEMOS["QuickCode"]} if quick else DEMOS
    for name, args in demos.items():
        shutil.copyfile(ROOT / (name + ".lean"), d / (name + ".lean"))
        run(["lean", "-j1", "-DwarningAsError=true", "--run", name + ".lean"] + args, name + ".log")
        require(read(d / (name + ".log")) == read(ROOT / (name + ".log")), name + " output")
    if "--keep" in sys.argv:
        dst = ROOT / ".lake" / "build" / "lib" / "lean"
        dst.mkdir(parents=True, exist_ok=True)
        for m in order:
            shutil.copyfile(d / (m + ".olean"), dst / (m + ".olean"))
    print("Fresh preview build and demo passed. Full theorem checks skipped." if quick else
          "Fresh build, replay and demo checks passed.")


def main():
    for line in read(ROOT / "SHA256SUMS").splitlines():
        want, name = line.split("  ", 1)
        require(Path(name).name == name, name)
        require(digest((ROOT / name).read_bytes()) == want, name)
    audit(ROOT)
    subprocess.run([sys.executable, str(ROOT / "check_examples.py")], check=True)
    with tempfile.TemporaryDirectory(prefix="convex-joint-") as td:
        d = Path(td)
        order = plan(d)
        check_project_replay(ROOT / "ProjectReplay.log", order)
        if "--hashes-only" not in sys.argv:
            build(d, order)


if __name__ == "__main__":
    main()

