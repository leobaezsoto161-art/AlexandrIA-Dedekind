#!/usr/bin/env python3
"""Reproduce the clean Lean build, export and six independent checker invocations.
Linux x86-64, Python 3.11+. Review code before execution; use a disposable environment.
This is a direct local replay, not the sandboxed Lake comparator.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time, zipfile, platform
import verify_paper_i as clean

BASE = Path(__file__).resolve().parent
HIST = BASE / 'Historical_Multicheck_Evidence'
H = json.loads((HIST / 'HistoricalAudit.json').read_text())
R19_SHA = 'f6e9d14ffa6820bb50053b2596be68feef294daeb8d50405ca19eda3bff630fc'
R19_EVIDENCE_SHA = '3f38c621084d18b7e642a4693f930bedb62fd5b89e0945dd987ac786254c416c'
ALLOW = {'propext','Classical.choice','Quot.sound'}
ADDITIONAL = ['FinalProof.eta_add_one_48','FinalProof.ExactLog.eta_log_T_56']
SOURCE = BASE / 'Modular_Units_and_Rademacher_Weights_Lean.zip'

def require(ok, msg):
    if not ok: raise RuntimeError(msg)

def sha(p):
    with Path(p).open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()

def digest_bytes(b): return hashlib.sha256(b).hexdigest()

def json_out(p, obj):
    p.write_text(json.dumps(obj, indent=2, ensure_ascii=False)+'\n')

def manifest_check(z):
    require(z.testzip() is None, 'ZIP CRC error')
    require(len(z.namelist()) == len(set(z.namelist())), 'Duplicate archive entry')
    entries = [line.split('  ',1) for line in z.read('SHA256SUMS.txt').decode().splitlines()]
    require(len(entries)==len({n for h,n in entries}), 'Duplicate manifest name')
    require({n for h,n in entries}|{'SHA256SUMS.txt'} == set(z.namelist()), 'Manifest inventory mismatch')
    require(all(digest_bytes(z.read(n))==h for h,n in entries), 'Manifest digest mismatch')

def env_clean(bin_dir):
    env = os.environ.copy()
    for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_HOME','LAKE_ARTIFACT_CACHE','LAKE_RESTORE_ARTIFACTS','LAKE_CACHE_DIR','LAKE_CONFIG','LAKE_CACHE_KEY','LAKE_CACHE_ARTIFACT_ENDPOINT','LAKE_CACHE_REVISION_ENDPOINT'):
        env.pop(k,None)
    env.update(PATH=str(bin_dir)+os.pathsep+str(Path.home()/'.elan/bin')+os.pathsep+env.get('PATH',''), ELAN_HOME=str(Path.home()/'.elan'), LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1', NO_COLOR='1', LAKE_ARTIFACT_CACHE='false', LAKE_RESTORE_ARTIFACTS='false')
    return env

def ensure_tools():
    require(sys.version_info >= (3,11), 'Python 3.11+ required')
    require(sys.platform.startswith('linux') and platform.machine() in ('x86_64','AMD64'), 'Exact historical binary hashes require Linux x86-64')
    home=Path.home()/'.elan'; bin_dir=home/'toolchains/leanprover--lean4---v4.36.0/bin'
    if not (bin_dir/'lean').is_file():
        for cmd in ('curl','git','sh'): require(shutil.which(cmd), 'Missing prerequisite: '+cmd)
        elan=home/'bin/elan'
        if not elan.is_file():
            with tempfile.TemporaryDirectory() as td:
                installer=Path(td)/'elan-init.sh'
                subprocess.run(['curl','-fsSL','https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh','-o',str(installer)],check=True)
                subprocess.run(['sh',str(installer),'-y','--default-toolchain','none'],check=True)
        subprocess.run([str(elan),'toolchain','install',H['lean_toolchain']],check=True)
    env=env_clean(bin_dir)
    require(subprocess.check_output([str(bin_dir/'lean'),'--githash'],env=env,text=True).strip()==H['lean_commit'],'Lean commit mismatch')
    expected={'leanexport':H['exporter_sha256'], **{v['binary']:v['binary_sha256'] for v in H['checker_receipts'].values()}}
    actual={}
    for name,want in expected.items():
        p=bin_dir/name
        require(p.is_file() and os.access(p,os.X_OK),'Missing bundled tool: '+name)
        actual[name]=sha(p)
        require(actual[name]==want, 'Historical binary fingerprint mismatch: '+name+'; do not substitute a different executable silently')
        print('PASS: exact executable hash',name,flush=True)
    return bin_dir,env,actual

def authenticate_build(repo,source,evidence,bin_dir,env):
    """Authenticate a successful build receipt and its present source/object inventory."""
    sd=sha(source)
    require(sd in (R19_SHA,clean.SOURCE_SHA),'Unrecognized source archive')
    if sd==R19_SHA:
        require(sha(evidence)==R19_EVIDENCE_SHA,'Original R19 evidence archive hash mismatch')
    with zipfile.ZipFile(evidence) as z:
        manifest_check(z)
        report=json.loads(z.read('Report.json')); objects=json.loads(z.read('CompiledModules.json')); checks=json.loads(z.read('DeclarationChecks.json'))
    require(report['status']=='PASS_CLEAN_SOURCE_BUILD_AND_38_DECLARATION_CHECKS','Build did not pass')
    require((report['source_sha256'],report['lean_commit'],report['project_objects_before_build'],report['modules'],report['declarations'])==(sd,H['lean_commit'],0,603,38),'Build receipt mismatch')
    require(report['declaration_sha256']==clean.CHECK_SHA and digest_bytes(json.dumps(checks,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode())==clean.CHECK_SHA,'Declaration digest mismatch')
    require(set(checks)==set(H['historical_named_targets'])|set(ADDITIONAL),'Declaration names mismatch')
    require(all(set(c['axioms'])<=ALLOW for c in checks.values()),'Unexpected axioms')
    with zipfile.ZipFile(source) as z:
        prefix='Paper_I_Lean_Source/'
        require(z.testzip() is None,'Source CRC error')
        for name in z.namelist():
            require(name.startswith(prefix) and '..' not in Path(name).parts,'Unsafe source entry')
            if name.endswith('/'): continue
            p=repo/name[len(prefix):]
            require(p.is_file() and sha(p)==digest_bytes(z.read(name)),'Source mismatch: '+name)
    require(sha(repo/'Audit91_Unified.lean')==H['original_wrapper_sha256'],'Historical wrapper mismatch')
    pins={p['name']:p['rev'] for p in json.loads((repo/'lake-manifest.json').read_text())['packages']}
    require(pins==report['dependency_pins'],'Dependency pin mismatch')
    for name,rev in pins.items():
        p=repo/'.lake/packages'/name
        require(subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],env=env,text=True).strip()==rev,'Dependency revision mismatch: '+name)
        require(not subprocess.check_output(['git','-C',str(p),'status','--porcelain','--untracked-files=no'],env=env,text=True).strip(),'Modified dependency: '+name)
    obj=repo/'.lake/build/lib/lean'
    require(len(objects)==603 and set(objects)=={p.relative_to(obj).as_posix() for p in obj.rglob('*.olean')},'Compiled inventory mismatch')
    require(all(sha(obj/n)==h for n,h in objects.items()),'Compiled object hash mismatch')
    print('PASS: source archive, build receipts, nine dependency pins and 603 compiled objects authenticated',flush=True)
    return obj,objects,report

def commands(bin_dir,exp,nanoda):
    # The recorded argument lists are authoritative; paths are substituted only.
    return {k:[str(bin_dir/v['binary']),*[str(nanoda) if a=='<NANODA_CONFIG>' else str(exp) if a=='<EXPORT>' else a for a in v['argv_template'][1:]]] for k,v in H['checker_receipts'].items()}

def run_logged(label,argv,cwd,env,log,timeout,stdout_file=None):
    print('START:',label,flush=True); t=time.monotonic(); code=None; err=None
    try:
        with log.open('wb') as lf:
            stream=stdout_file.open('wb') if stdout_file else lf
            try:
                with subprocess.Popen([str(a) for a in argv],cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=stream,stderr=lf if stdout_file else subprocess.STDOUT,start_new_session=True) as p:
                    try:
                        while True:
                            try:
                                code=p.wait(timeout=30); break
                            except subprocess.TimeoutExpired:
                                elapsed=time.monotonic()-t
                                print(f'RUNNING: {label} | {int(elapsed)}s',flush=True)
                                if elapsed>=timeout: raise TimeoutError(f'{label} exceeded {timeout}s')
                    except BaseException:
                        import signal
                        if p.poll() is None:
                            os.killpg(p.pid,signal.SIGTERM)
                            try: p.wait(timeout=10)
                            except subprocess.TimeoutExpired:
                                os.killpg(p.pid,signal.SIGKILL);p.wait()
                        raise
            finally:
                if stdout_file: stream.close()
    except Exception as e: err=str(e)
    result={'status':'PASS' if code==0 and err is None else 'FAILED_OR_INCOMPLETE','exit':code,'error':err,'elapsed_seconds':round(time.monotonic()-t,3),'argv':[str(a) for a in argv],'log':log.name,'log_sha256':sha(log) if log.is_file() else None}
    print(result['status']+': '+label,flush=True)
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,default=SOURCE)
    p.add_argument('--existing-repo',type=Path,help='Reuse an authenticated completed build (requires --build-evidence)')
    p.add_argument('--build-evidence',type=Path,help='Evidence ZIP from the completed build')
    p.add_argument('--all-38',action='store_true',help='Also export the two final eta translation declarations; new expanded target set')
    p.add_argument('--preflight',action='store_true',help='Install/check exact toolchain executables only')
    p.add_argument('--timeout',type=int,default=14400,help='Timeout per export/checker, seconds')
    args=p.parse_args()
    require(bool(args.existing_repo)==bool(args.build_evidence),'Provide both --existing-repo and --build-evidence, or neither')
    require(args.timeout>0,'Timeout must be positive')
    source=args.source.resolve()
    bin_dir,env,bins=ensure_tools()
    if args.preflight: print('PASS_PREFLIGHT_ONLY (no proofs checked)');return
    require(source.is_file(),'Source archive missing')
    if args.existing_repo:
        repo=args.existing_repo.resolve(); evidence=args.build_evidence.resolve()
    else:
        require(sha(source)==clean.SOURCE_SHA,'Automatic fresh build expects the distribution source archive; use original verifier for R19')
        evidence=Path(clean.verify(source)).resolve()
        require(evidence.name.endswith('_Evidence.zip'),'Unexpected verifier evidence path')
        repo=evidence.parent/evidence.name.removesuffix('_Evidence.zip')/'Paper_I_Lean_Source'
    obj,objects,build=authenticate_build(repo,source,evidence,bin_dir,env)
    work=Path(tempfile.mkdtemp(prefix='Modular_Units_Multicheck_',dir=Path.cwd()))
    report={'status':'FAILED_OR_INCOMPLETE','scope':'38 final declarations' if args.all_38 else '36 historical named targets','historical_audit_replay':not args.all_38,'source_sha256':sha(source),'build_evidence_sha256':sha(evidence),'lean_commit':H['lean_commit'],'binary_sha256':bins,'checkers':{},'limits':['Direct checker execution, not a sandboxed comparator.','A new export can differ byte-for-byte from the historical export.','No independent human peer review.']}
    exp=work/'Unified.ndjson'; wrapper=None; extra_objects=[]
    try:
        targets=list(H['export_targets']); module=H['original_wrapper_module']
        if args.all_38:
            # Extra audit wrapper in the working tree, not part of the original 603 modules.
            module='PublicationAudit38'; candidate=repo/(module+'.lean')
            require(not candidate.exists() and not list(obj.glob(module+'.*')),'Audit wrapper already exists')
            wrapper=candidate
            wrapper.write_text('import Audit91_Unified\nimport Dedekind.EtaTranslation48\nimport Dedekind.PaperI_ExactLogEta56\n')
            result=run_logged('CompileAudit38Wrapper',[bin_dir/'lake','env',bin_dir/'lean','-j1','-o',obj/(module+'.olean'),wrapper],repo,env,work/'CompileAudit38Wrapper.log',args.timeout)
            report['wrapper_compile']=result; require(result['status']=='PASS','Expanded audit wrapper failed')
            targets=list(H['historical_named_targets'])+ADDITIONAL+[t for t in targets if t not in H['historical_named_targets']]
        require(len(targets)==len(set(targets)),'Duplicate export target')
        report['named_targets']=list(H['historical_named_targets'])+(ADDITIONAL if args.all_38 else [])
        report['export_targets']=targets
        export_result=run_logged('UnifiedExport',[bin_dir/'lake','env',bin_dir/'leanexport',module,'--',*targets],repo,env,work/'Export.log',args.timeout,exp)
        report['export_command']=export_result
        require(export_result['status']=='PASS' and exp.is_file() and exp.stat().st_size>0,'Unified export failed')
        exhash=sha(exp); report['export_sha256']=exhash; report['export_bytes']=exp.stat().st_size
        report['historical_export_byte_match']=(exhash==H['original_export_sha256'])
        print('EXPORT SHA256:',exhash,'BYTES:',exp.stat().st_size,flush=True)
        cfg=dict(H['nanoda_configuration']);cfg['export_file_path']=str(exp);nanoda=work/'nanoda.json';json_out(nanoda,cfg)
        for key,argv in commands(bin_dir,exp,nanoda).items():
            require(sha(exp)==exhash,'Export changed before '+key)
            result=run_logged(key,argv,work,env,work/(key+'.log'),args.timeout)
            result['binary_sha256']=sha(argv[0]);result['export_sha256']=exhash
            result['export_unchanged']=(sha(exp)==exhash)
            report['checkers'][key]=result;json_out(work/'Report.json',report)
            require(result['export_unchanged'],'Export changed during '+key)
        require(len(report['checkers'])==6 and all(v['status']=='PASS' for v in report['checkers'].values()),'One or more checker runs failed or did not finish')
        require(all(sha(obj/n)==h for n,h in objects.items()),'Original compiled objects changed')
        require(all(sha(bin_dir/name)==h for name,h in bins.items()),'Toolchain executable changed')
        report['row_coverage']={k:31 for k in report['checkers']}
        report['status']='PASS_SIX_CHECKERS_38_TARGETS' if args.all_38 else 'PASS_SIX_CHECKERS_36_HISTORICAL_TARGETS'
    except BaseException as e:
        report['error']=str(e);raise
    finally:
        if wrapper is not None:
            wrapper.unlink(missing_ok=True)
            for f in obj.glob('PublicationAudit38.*'):
                if f.is_file(): f.unlink()
        json_out(work/'Report.json',report)
        # Retain the raw export next to the evidence, not inside the small evidence ZIP.
        bundle=work.parent/(work.name+'_Evidence.zip')
        files=[f for f in sorted(work.iterdir()) if f.is_file() and f!=exp]
        with zipfile.ZipFile(bundle,'w',zipfile.ZIP_DEFLATED) as z:
            for f in files:z.write(f,f.name)
            z.writestr('SHA256SUMS.txt',''.join(f'{sha(f)}  {f.name}\n' for f in files))
        print('FINAL STATUS:',report['status'],flush=True)
        print('MULTICHECK EVIDENCE:',bundle,'SHA256:',sha(bundle),flush=True)
        if exp.is_file(): print('RAW EXPORT:',exp,flush=True)
        print('CLEAN BUILD EVIDENCE:',evidence,flush=True)

if __name__=='__main__': main()
