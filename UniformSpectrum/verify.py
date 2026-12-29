"""Reproduce the checks of the open convex code distribution."""
import hashlib
import os
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = [
  "Three",
  "Hierarchy",
  "SimplexFixedPoint",
  "Cover",
  "Tables",
  "Complete",
  "Statements",
  "Stabilization",
  "Locality",
  "Compiler",
  "EffectiveUpper",
  "BinaryExtension",
  "TrackedTape",
  "MultipleRows",
  "EffectiveBoard",
  "OrbitRead",
  "SingleLabel",
  "GeometricTracks",
  "CrossReadout",
  "FullImage",
  "ExactRequest",
  "LastTest",
  "Graft",
  "RigidRead",
  "Seven",
  "TransferCE",
  "DenseOrbit",
  "RationalSetup",
  "FieldProgram",
  "WordCompiler",
  "ArithmeticBridge",
  "BallCompiler",
  "OpenLabels",
  "SliceField",
  "NormalizedRead",
  "FiniteSigns",
  "SignJumps",
  "SignedPR",
  "SignAccess",
  "AccessLoop",
  "PolyLists",
  "PolySize",
  "SignIndex",
  "SignSamples",
  "IndexAlgorithm",
  "IndexAccess",
  "SignRealizable",
  "RealElim",
  "FracAccess",
  "ProgramAccess",
  "OrdinaryComplete",
  "RationalTests",
  "FiniteElim",
  "FastNames",
  "FastField",
  "VectorNames",
  "CurveNames",
  "RationalVectors",
  "Observations",
  "FormBounds",
  "ExtractForms",
  "ConvexRecognition",
  "Simultaneous",
  "Promise",
  "EffectivityGap",
  "DenseSamples",
  "SupportTest",
  "SampleBalls",
  "SampleEquiv",
  "SignedWitness",
  "Specialize",
  "RealLanguage",
  "ShapeTheory",
  "SpecializedModel",
  "SemialgebraicModel",
  "SensorSplit",
  "CurveSplit",
  "EventualSigns",
  "StableConic",
  "ConicLimit",
  "Oscillation",
  "AnalyticSigns",
  "ArcSigns",
  "SwapArc",
  "BasedGauge",
  "BoundaryAccumulation",
  "ComponentGaps",
  "FramePlane",
  "Barriers",
  "PairedCones",
  "ExcludedLevel",
  "Fragmentation",
  "BoardCopies",
  "ExactAtoms",
  "AtomDrawing",
  "AffineSection",
  "GeometricPromise",
  "AtomicPromise",
  "RecognitionTypes",
  "MainTheorems",
  "GeometryTheorems",
  "LevelClosure",
  "PartialGraph",
  "GraphRecursion",
  "OracleGraph",
  "OracleSeparation",
  "RelativeRecognition",
  "OrdinaryPositive",
  "DisjointWords",
  "DisjointModels",
  "OpenCubes",
  "EffectiveCubes",
  "DisjointUnion",
  "UnionGeometry",
  "PairedRecognition",
  "PositiveInfo",
  "PositiveClosure",
  "PositiveNames",
  "PositiveField",
  "RelativeOpen",
  "RelativeForms",
  "RelativeOrbit",
  "UniversalInstance",
  "BinarySeparator",
  "BinaryBranch",
  "SpecifiedLimits",
  "Thresholds",
  "ThresholdTest",
  "ThresholdOpen",
  "CoherentChoice",
  "UniversalModel",
  "GraphEvidence",
  "OraclePrefixes",
  "GraphCriterion",
  "OracleModels",
  "BinaryDNR",
  "OracleThreshold",
  "FrozenImage",
  "FinitePalette",
  "PanelBalls",
  "RelativePanels",
  "RelativeSerialize",
  "PrescribePrefix",
  "ProgramSpectrum",
  "ExactSeparation",
  "SeparationSpectrum",
  "SquareBalance",
  "SquareRecords",
  "SquareDecode",
  "SquareRepair",
  "SquareTests",
  "PaletteOps",
  "BinaryPaths",
  "TreeVectors",
  "TreeEquations",
  "SquareAccess",
  "SingleCell",
  "BoundedImage",
  "PairBoard",
  "PairDecode",
  "PairReadings",
  "PairGeometry",
  "PairOrbit",
  "PairTransfer",
  "RepairRepresentation",
  "ClosedClass",
  "PathSpectrum",
  "RowAvoidance",
  "GatedSquares",
  "IndexedReadout",
  "ExteriorRows",
  "ComputedTable",
  "UniformSpectrum",
  "SpectrumOrder"
]
THEOREMS = [
  "FieldProgram.unbounded_primitive",
  "RealDec.computes",
  "RealDec.extract",
  "ConvexRecognition.both",
  "NeuralCode.both",
  "NeuralCode.gaps",
  "NeuralCode.promised",
  "NeuralCode.simultaneous_classification",
  "NeuralCode.fixed_strict",
  "NeuralCode.fixed_relative",
  "NeuralCode.maximal_degree",
  "NeuralCode.separation_spectrum",
  "PathCodes.closed_class",
  "NeuralCode.path_spectrum",
  "RowAvoidance.simultaneous",
  "PathCodes.Indexed.family",
  "PathCodes.Indexed.active",
  "PathCodes.Indexed.repair_line",
  "UniformCodes.read_model",
  "UniformCodes.choose_background",
  "UniformCodes.exact_outer",
  "UniformCodes.algorithm",
  "UniformCodes.path_table",
  "NeuralCode.unrestricted_spectrum",
  "NeuralCode.uniform_path_spectrum",
  "NeuralCode.indices_of_family",
  "NeuralCode.index_of_class",
  "NeuralCode.uniform_order",
  "NeuralCode.unbounded_on_full"
]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PIN = '0df444a360eaa60ab8c11dca51a86af692955474'

def inspect_audit(log):
    for name in THEOREMS:
        match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if not match:
            raise RuntimeError('No axiom report for ' + name)
        found = set(t.strip() for t in match.group(1).split(','))
        if not found <= ALLOWED:
            raise RuntimeError('Unexpected axiom in ' + name + ' ' + repr(found))

def verify_hashes():
    names = set()
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        wanted, path = line.split('  ', 1)
        f = ROOT / path
        if not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest() != wanted:
            raise ValueError('Modified or missing file ' + path)
        names.add(path)
    for name in MODULES + ['ReviewUniform']:
        for suffix in ['.lean', '.log', '.replay']:
            if name + suffix not in names:
                raise ValueError('Missing entry for ' + name + suffix)
        msg = (ROOT/(name+'.replay')).read_text(encoding='utf8').strip()
        if msg != 'replaying ' + name:
            raise ValueError('Unexpected replay for ' + name)
    audit = json.loads((ROOT/'audit.json').read_text(encoding='utf8'))
    if audit['mathlib'] != PIN or audit['declarations'] != THEOREMS:
        raise ValueError('Incorrect pin or theorem list')
    if [r['module'] for r in audit['modules']] != MODULES + ['ReviewUniform']:
        raise ValueError('Incorrect module list')
    seen = set()
    for row in audit['modules']:
        m = row['module']
        for suffix, key in [('.lean', 'source'), ('.log', 'compile'), ('.replay', 'replay')]:
            if hashlib.sha256((ROOT/(m+suffix)).read_bytes()).hexdigest() != row[key]:
                raise ValueError('Audit record mismatch for ' + m+suffix)
        imports = re.findall(r'^import +(\w+)', (ROOT/(m+'.lean')).read_text(encoding='utf8'), re.M)
        if imports != row['imports'] or set(imports) - {'Mathlib'} - seen:
            raise ValueError('Import order mismatch for ' + m)
        if m == 'ReviewUniform' and imports != MODULES:
            raise ValueError('The joint audit must import every module')
        seen.add(m)
    inspect_audit((ROOT/'ReviewUniform.log').read_text(encoding='utf8'))
    print('Hashes, imports, replay records and selected axiom reports verified.', flush=True)

def main():
    verify_hashes()
    if '--hashes-only' in sys.argv:
        return
    env = os.environ.copy()
    version = subprocess.check_output(['lean','--version'],text=True,cwd=ROOT,env=env).strip()
    print(version, flush=True)
    if '4.33.1' not in version:
        raise RuntimeError('Expected Lean 4.33.1')
    lib = ROOT/'.lake'/'packages'/'mathlib'
    if (lib/'.git').exists():
        rev = subprocess.check_output(['git','-C',str(lib),'rev-parse','HEAD'],text=True).strip()
        if rev != PIN:
            raise RuntimeError('Mathlib revision mismatch')
    prefix = Path(subprocess.check_output(['lean','--print-prefix'],text=True,cwd=ROOT,env=env).strip())
    env['PATH'] = str(prefix/'bin') + os.pathsep + env['PATH']
    # LEAN_PATH entries passed by Lake may be relative to the package.
    paths = [str(Path(x).resolve()) for x in env.get('LEAN_PATH','').split(os.pathsep) if x]
    with tempfile.TemporaryDirectory(prefix='code-rebuild-') as folder:
        tmp = Path(folder)
        env['LEAN_PATH'] = os.pathsep.join([folder]+[x for x in paths if Path(x)!=ROOT])
        for m in MODULES + ['ReviewUniform']:
            name = m+'.lean'
            (tmp/name).write_bytes((ROOT/name).read_bytes())
            print('Checking',m,flush=True)
            out = subprocess.run(['lean','-j4','-DwarningAsError=true','-o',m+'.olean',name],
                cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = out.stdout.decode('utf8',errors='replace')
            if out.returncode or 'sorryAx' in log:
                raise RuntimeError(log)
            if m == 'ReviewUniform':
                inspect_audit(log)
        if '--compile-only' not in sys.argv:
            for m in MODULES + ['ReviewUniform']:
                proc = subprocess.run(['leanchecker','--verbose',m],cwd=tmp,env=env,check=True,
                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                msg = proc.stdout.decode('utf8',errors='replace').strip()
                if msg != 'replaying '+m:
                    raise RuntimeError(msg)
                print(msg,flush=True)
    print('All requested checks completed.')

if __name__ == '__main__':
    main()
