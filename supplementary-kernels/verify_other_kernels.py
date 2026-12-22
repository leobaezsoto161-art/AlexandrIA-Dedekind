#!/usr/bin/env python3
"""Optional six-checker audit of a completed, authenticated Lean build.
Never initiates a full source build. Linux x86-64, Python 3.11+.
"""
import argparse
from pathlib import Path
import subprocess
import sys


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source', type=Path, required=True, help='Exact source ZIP used for the completed Lean build')
    p.add_argument('--existing-repo', type=Path, required=True, help='Retained completed Lean working tree, including dependencies and objects')
    p.add_argument('--build-evidence', type=Path, required=True, help='Successful evidence ZIP from that same build')
    p.add_argument('--historical-36', action='store_true', help='Replay the historical 36-target scope instead of all 38 final declarations')
    p.add_argument('--timeout', type=int, default=14400, help='Seconds per export/checker')
    a = p.parse_args()
    if not a.source.is_file() or not a.build_evidence.is_file() or not a.existing_repo.is_dir():
        p.error('Source ZIP, existing project directory and corresponding build evidence must exist. No build will be started.')
    if a.timeout <= 0:
        p.error('Timeout must be positive.')
    if not (a.existing_repo / '.lake/build/lib/lean').is_dir():
        p.error('Compiled project objects missing. Retain the completed Lean build; this supplement will not rebuild it.')
    command = [sys.executable, '-u', str(Path(__file__).resolve().with_name('reproduce_all.py')),
               '--source', str(a.source.resolve()), '--existing-repo', str(a.existing_repo.resolve()),
               '--build-evidence', str(a.build_evidence.resolve()), '--timeout', str(a.timeout)]
    if not a.historical_36:
        command.append('--all-38')
    return subprocess.run(command).returncode


if __name__ == '__main__':
    sys.exit(main())
