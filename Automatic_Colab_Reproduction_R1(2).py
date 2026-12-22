# Automatic public reproduction of Soto (2026), DOI 10.5281/zenodo.25314065
# Paste this entire file into ONE Python cell in a disposable Linux x86-64 Colab.
# No private archives, uploads or project objects are needed for a fresh run.
# This launcher is an orchestration layer; the published verifiers are unchanged.
import codecs
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time
import zipfile

NAME = 'Modular_Units_and_Rademacher_Weights_Final_Publication.zip'
URL = 'https://zenodo.org/records/25314065/files/' + NAME + '?download=1'
PACKAGE_SHA = '178e8e3c8d5b0c47170918a7381756a1ee2b78c9c564744583d8249885dca64f'
SOURCE_SHA = '2545edf1627ebb5d74c281ca77a5438e988da32491c1f9475730693c370fd869'
CHECK_SHA = '2d8ff68fb0ab93a1c02b8340f793ac7c58bc40c9d85f634e9300d813f616823e'
CLEAN_PASS = 'PASS_CLEAN_SOURCE_BUILD_AND_38_DECLARATION_CHECKS'
MULTI_PASS = 'PASS_SIX_CHECKERS_36_HISTORICAL_TARGETS'
# Reuse ONLY a completed, authenticated clean build from this same runtime.
# False forces a new clean build; no reuse of pre-publication R19 objects.
REUSE_COMPLETED_BUILD = True


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def activity(pid, cwd):
    # Diagnostics, not proof of successful verification.
    try:
        p = subprocess.run(['ps', '-s', str(pid), '-o', 'pid,stat,pcpu,etime,comm', '--sort=-pcpu'],
                           capture_output=True, text=True, timeout=5)
        lines = p.stdout.strip().splitlines()[:7]
        if lines:
            print('\n' + '\n'.join(lines), flush=True)
    except (OSError, subprocess.TimeoutExpired):
        pass
    try:
        counts = [sum(1 for _ in q.rglob('*.olean')) for q in Path(cwd).glob(
            'Paper_I_clean_*/Paper_I_Lean_Source/.lake/build/lib/lean')]
        if counts:
            print('Project .olean files on disk (not yet certified):', max(counts), '/ 603', flush=True)
    except OSError:
        pass
    print('Free disk: %.1f GiB' % (shutil.disk_usage(cwd).free / 2**30), flush=True)


def run_live(label, args, cwd, log, timeout=None, heartbeat=30):
    """Tail a real log from the notebook main thread, including silent subprocesses."""
    print('\nSTART:', label, '\nCommand:', ' '.join(map(str, args)), flush=True)
    started = time.monotonic()
    next_beat = started + heartbeat
    env = dict(os.environ, PYTHONUNBUFFERED='1')
    decoder = codecs.getincrementaldecoder('utf-8')(errors='replace')
    log = Path(log)
    with log.open('wb') as writer:
        p = subprocess.Popen(list(map(str, args)), cwd=cwd, env=env,
                             stdin=subprocess.DEVNULL, stdout=writer,
                             stderr=subprocess.STDOUT, start_new_session=True)
        try:
            with log.open('rb') as reader:
                while True:
                    chunk = reader.read(65536)
                    if chunk:
                        print(decoder.decode(chunk), end='', flush=True)
                    now = time.monotonic()
                    if now >= next_beat:
                        print('\nHEARTBEAT:', label, '| elapsed', int(now-started),
                              's | PID', p.pid, '| log bytes', log.stat().st_size, flush=True)
                        activity(p.pid, cwd)
                        next_beat = now + heartbeat
                    if timeout is not None and now-started > timeout and p.poll() is None:
                        raise TimeoutError(label + ' exceeded the stage time limit; see log: ' + str(log))
                    rc = p.poll()
                    if rc is not None and not chunk:
                        rest = reader.read()
                        print(decoder.decode(rest, final=True), end='', flush=True)
                        break
                    if not chunk:
                        time.sleep(1)
            require(rc == 0, f'{label} failed (exit {rc}); see {log}')
        except BaseException:
            if p.poll() is None:
                try:
                    os.killpg(p.pid, signal.SIGTERM)
                    p.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    p.wait()
                except ProcessLookupError:
                    pass
            raise
    print('PASS:', label, '| elapsed', int(time.monotonic()-started), 's', flush=True)


def read_receipt(path):
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        require(len(names) == len(set(names)) and z.testzip() is None, 'Evidence ZIP integrity failure')
        rows = [line.split('  ', 1) for line in z.read('SHA256SUMS.txt').decode().splitlines() if line]
        require(len(rows) == len({n for _, n in rows}), 'Duplicate receipt manifest entry')
        require({n for _, n in rows} | {'SHA256SUMS.txt'} == set(names), 'Receipt inventory mismatch')
        for digest, name in rows:
            require(hashlib.sha256(z.read(name)).hexdigest() == digest, 'Evidence hash mismatch: ' + name)
        return json.loads(z.read('Report.json'))


def clean_receipt(path):
    report = read_receipt(path)
    require((report.get('status'), report.get('source_sha256'), report.get('modules'),
             report.get('declarations'), report.get('project_objects_before_build'),
             report.get('declaration_sha256')) == (CLEAN_PASS, SOURCE_SHA, 603, 38, 0, CHECK_SHA),
            'Clean-source receipt is incomplete or has unexpected scope')
    repo = path.parent / path.name.removesuffix('_Evidence.zip') / 'Paper_I_Lean_Source'
    require(repo.is_dir(), 'Completed build tree not present')
    return repo


def main():
    require(sys.version_info >= (3, 11) and sys.platform.startswith('linux')
            and platform.machine() in ('x86_64', 'AMD64'), 'Linux x86-64 and Python 3.11+ required')
    require(all(shutil.which(x) for x in ('curl','git','sh')), 'Missing curl, git or sh')
    root = (Path('/content') if Path('/content').is_dir() else Path.cwd()) / 'Soto_Public_Reproduction_R1'
    root.mkdir(exist_ok=True)
    logs = root / ('LauncherLogs_' + time.strftime('%Y%m%d_%H%M%S') + '_' + str(os.getpid()))
    logs.mkdir(exist_ok=False)
    archive = root / NAME
    package = root / 'PublishedPackage'
    package.mkdir(exist_ok=True)
    summary = {'status': 'FAILED_OR_INCOMPLETE', 'doi': '10.5281/zenodo.25314065',
               'package_sha256': PACKAGE_SHA, 'stages': {}, 'reused_completed_build': False}
    evidence = multi = None
    stage = 'download'
    try:
        print('PUBLIC-ONLY REPRODUCTION | workspace:', root, flush=True)
        print('Existing workspace can preserve a completed clean build during this runtime.', flush=True)
        if not archive.is_file() or sha(archive) != PACKAGE_SHA:
            part = archive.with_suffix('.partial')
            run_live('1/5 Download Zenodo package', ['curl','--fail','--location','--retry','3',
                '--connect-timeout','30','--max-time','600','--show-error','--output',part,URL],
                root, logs/'01_download.log', timeout=1800)
            require(sha(part) == PACKAGE_SHA, 'Downloaded publication SHA-256 mismatch')
            part.replace(archive)
        require(sha(archive) == PACKAGE_SHA, 'Public archive SHA-256 mismatch')
        print('PASS: exact published archive SHA-256', sha(archive), flush=True)
        summary['stages'][stage] = 'PASS'
        stage = 'integrity'
        # Re-extract only authenticated publication bytes, not the user's private files.
        with zipfile.ZipFile(archive) as z:
            require(z.testzip() is None, 'Package ZIP CRC failure')
            for name in z.namelist():
                require(not Path(name).is_absolute() and '..' not in Path(name).parts, 'Unsafe archive path')
            z.extractall(package)
        run_live('2/5 Offline package integrity', [sys.executable,'-u','check_package.py'],
                 package, logs/'02_integrity.log', timeout=300)
        require('PASS_OFFLINE_INTEGRITY' in (logs/'02_integrity.log').read_text(errors='replace'),
                'Missing package integrity success marker')
        summary['stages'][stage] = 'PASS'
        stage = 'toolchain'
        run_live('3/5 Install and authenticate toolchain + seven executables',
                 [sys.executable,'-u','reproduce_all.py','--preflight'], package, logs/'03_preflight.log', timeout=2700)
        require('PASS_PREFLIGHT_ONLY' in (logs/'03_preflight.log').read_text(errors='replace'), 'Missing preflight success marker')
        summary['stages'][stage] = 'PASS'
        stage = 'clean_build'
        source = package / 'Modular_Units_and_Rademacher_Weights_Lean.zip'
        require(sha(source) == SOURCE_SHA, 'Distribution source hash mismatch')
        if REUSE_COMPLETED_BUILD:
            for candidate in sorted(package.glob('Paper_I_clean_*_Evidence.zip'), key=lambda p:p.stat().st_mtime, reverse=True):
                try:
                    repo = clean_receipt(candidate)
                except Exception as exc:
                    print('Ignoring incomplete/unusable build receipt:', candidate.name, str(exc), flush=True)
                    continue
                evidence = candidate
                summary['reused_completed_build'] = True
                print('REUSE: completed public-source build receipt; full source/object authentication follows in stage 5.', flush=True)
                break
        if evidence is None:
            old = set(package.glob('Paper_I_clean_*_Evidence.zip'))
            run_live('4/5 Clean source build + 38 exact declaration checks',
                     [sys.executable,'-u','verify_paper_i.py',source], package, logs/'04_clean_build.log')
            new = set(package.glob('Paper_I_clean_*_Evidence.zip')) - old
            require(len(new) == 1, 'Expected exactly one new clean build receipt')
            evidence = new.pop()
            repo = clean_receipt(evidence)
        summary['stages'][stage] = 'PASS_RECEIPT_PENDING_FULL_AUTHENTICATION' if summary['reused_completed_build'] else 'PASS'
        summary['clean_evidence_sha256'] = sha(evidence)
        print('Clean evidence:', evidence, flush=True)
        stage = 'six_checkers'
        old = set(package.glob('Modular_Units_Multicheck_*_Evidence.zip'))
        # No duplicate compilation: the published runner verifies the source, pins,
        # receipt and all 603 object hashes before it exports or checks anything.
        run_live('5/5 Authenticate build, export and execute six checkers (36 historical targets)',
                 [sys.executable,'-u','reproduce_all.py','--source',source,'--existing-repo',repo,
                  '--build-evidence',evidence], package, logs/'05_six_checkers.log')
        new = set(package.glob('Modular_Units_Multicheck_*_Evidence.zip')) - old
        require(len(new) == 1, 'Expected exactly one new multi-checker receipt')
        multi = new.pop()
        report = read_receipt(multi)
        require(report.get('status') == MULTI_PASS and report.get('source_sha256') == SOURCE_SHA
                and report.get('build_evidence_sha256') == sha(evidence), 'Wrong multi-checker result')
        require(len(report.get('named_targets',[])) == 36 and len(set(report['named_targets'])) == 36,
                'Expected 36 historical named targets')
        require(len(report.get('checkers',{})) == 6 and all(v.get('status') == 'PASS' and v.get('exit') == 0
                and v.get('export_unchanged') is True for v in report['checkers'].values()), 'Six-checker gate failed')
        require(report.get('row_coverage') == {k:31 for k in report['checkers']}, 'Row coverage mismatch')
        summary['stages']['clean_build'] = 'PASS'
        summary['stages'][stage] = 'PASS'
        summary['multi_evidence_sha256'] = sha(multi)
        summary['status'] = 'PASS_PUBLIC_SOURCE_603_MODULES_38_DECLARATIONS_SIX_CHECKERS_36_TARGETS'
    except BaseException as exc:
        summary['failed_stage'] = stage
        summary['error'] = repr(exc)
        print('\nFAILED OR INCOMPLETE:', stage, repr(exc), flush=True)
        raise
    finally:
        (logs/'LauncherReport.json').write_text(json.dumps(summary, indent=2)+'\n')
        result = root / (logs.name + '_Evidence.zip')
        with zipfile.ZipFile(result,'w',zipfile.ZIP_DEFLATED) as z:
            for p in sorted(logs.iterdir()):
                if p.is_file(): z.write(p, 'Launcher/'+p.name)
            for p in (evidence,multi):
                if p is not None and p.is_file(): z.write(p, p.name)
        print('\nFINAL STATUS:', summary['status'], flush=True)
        print('Evidence bundle:', result, flush=True)
        print('Evidence SHA-256:', sha(result), flush=True)
        print('Raw export and working build remain in:', package, flush=True)
        print('In Colab, download the evidence ZIP from the Files panel before ending the runtime.', flush=True)


if __name__ == '__main__':
    main()
