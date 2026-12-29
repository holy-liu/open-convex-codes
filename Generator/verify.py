"""Rebuild the complete extension from the pinned prior proof distribution."""
from pathlib import Path
import hashlib, os, re, runpy, subprocess, sys, tempfile, zipfile

ROOT = Path(__file__).resolve().parent
BASE = "99e3e28d684cbbc50bea6bb1499230d56c753ec2349eca31250187ba31d8659a"
MODULES = ["FrozenRoot","ZeroMenu","LocalCertificate","ExteriorCertificate","IncreasingTables","RowBarrier","ExecutableCodes","SafetyGraph","StageSearch","RunCore","Run","RuntimeProof"]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def audit_logs(d):
    count = 0
    for m in MODULES:
        report = (d/(m+'.log')).read_text(encoding='utf-8-sig')
        replay = (d/(m+'.replay')).read_text(encoding='utf-8-sig').strip()
        if replay != 'replaying '+m or 'sorryAx' in report or 'error:' in report:
            raise ValueError((m, report, replay))
        names = re.findall(r'^#print axioms (\S+)', (d/(m+'.lean')).read_text(encoding='utf-8-sig'),re.M)
        for name in names:
            ok = [s for s in report.splitlines() if ('.'+name+"' " in s or "'"+name+"' " in s)]
            if len(ok)!=1:
                raise ValueError((m, name, report))
            s = ok[0]
            if 'does not depend on any axioms' not in s:
                deps = set(re.search(r'\[(.*?)\]',s)[1].split(', '))
                if deps-{'propext','Quot.sound','Classical.choice'}:
                    raise ValueError((m, deps))
            count += 1
    print('Checked', len(MODULES), 'replay reports and',count,'axiom reports.')

def verify_files():
    if digest(ROOT/'UniformSpectrum.zip') != BASE:
        raise ValueError('Incorrect base archive')
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        want, path = line.split('  ',1)
        if digest(ROOT/path)!=want:
            raise ValueError(path)
    def src(m): return (ROOT/(m+'.lean')).read_text(encoding='utf-8-sig').strip()
    if src('Neural') != src('RunCore')+'\n\n'+src('Run').removeprefix('import RunCore\n\n'):
        raise ValueError('Standalone runner differs from the reviewed source')
    audit_logs(ROOT)
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        for name in ['Smoke.log','verify_examples.py']:
            (t/name).write_bytes((ROOT/name).read_bytes())
        subprocess.run([sys.executable,'verify_examples.py'],cwd=t,check=True)
        if (t/'examples.json').read_text()!= (ROOT/'examples.json').read_text():
            raise ValueError('Example output mismatch')
    print('File digests and CLI source match.')

def main():
    verify_files()
    if '--hashes-only' in sys.argv:
        return
    version = subprocess.check_output(['lean','--version'],text=True)
    if '4.33.1' not in version:
        raise RuntimeError(version)
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    lib = ROOT/'.lake'/'packages'/'mathlib'
    if (lib/'.git').exists():
        rev=subprocess.check_output(['git','-C',str(lib),'rev-parse','HEAD'],text=True).strip()
        if rev!='0df444a360eaa60ab8c11dca51a86af692955474':
            raise RuntimeError('Incorrect Mathlib revision')
    with tempfile.TemporaryDirectory(prefix='nc-build-') as tmp:
        t=Path(tmp)
        env['LEAN_PATH']=os.pathsep.join([tmp]+[p for p in paths if Path(p)!=ROOT])
        with zipfile.ZipFile(ROOT/'UniformSpectrum.zip') as archive:
            for name in archive.namelist():
                p=Path(name)
                if p.suffix=='.lean' or p.name=='verify.py':
                    (t/p.name).write_bytes(archive.read(name))
        base=runpy.run_path(str(t/'verify.py'))['MODULES']
        def run(cmd,log):
            with (t/log).open('wb') as out:
                r=subprocess.run(cmd,cwd=t,env=env,stdout=out,stderr=subprocess.STDOUT)
            if r.returncode:
                raise RuntimeError((cmd,(t/log).read_text(encoding='utf-8',errors='replace')[:4000]))
        for m in base+MODULES:
            print('Checking',m,flush=True)
            if m in MODULES:
                (t/(m+'.lean')).write_bytes((ROOT/(m+'.lean')).read_bytes())
            run(['lean','-j4','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],m+'.log')
            if m in MODULES or '--replay-base' in sys.argv:
                run(['leanchecker','--verbose',m],m+'.replay')
        audit_logs(t)
        for name in ['Smoke.lean','verify_examples.py']:
            (t/name).write_bytes((ROOT/name).read_bytes())
        run(['lean','-DwarningAsError=true','Smoke.lean'],'Smoke.log')
        subprocess.run([sys.executable,'verify_examples.py'],cwd=t,check=True)
        print('Fresh build and checks passed.')

if __name__=='__main__':
    main()

