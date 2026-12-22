"""Independent Kural–Girstmair proof reproduction, from source only. Python 3.11+, Linux.
Usage: python3 verify_paper_i.py Modular_Units_and_Rademacher_Weights_Lean.zip
Command-line only; notebook front ends may call verify(path) explicitly.
"""
from pathlib import Path
import os, sys, json, hashlib, zipfile, re, subprocess, tempfile
import argparse, shutil, threading, time

SOURCE_SHA = "2545edf1627ebb5d74c281ca77a5438e988da32491c1f9475730693c370fd869"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
CHECK_SHA = "2d8ff68fb0ab93a1c02b8340f793ac7c58bc40c9d85f634e9300d813f616823e"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def parse_checks(output, names):
    checks = {}
    for name in names:
        q = re.escape(name)
        pattern = (rf"(?m)^{q}\s*(?::|\()[\s\S]*?"
                   rf"^'{q}'\s+(?:depends on axioms:\s*"
                   rf"\[(?P<ax>[^\]]*)\]|does not depend on any axioms)\s*$")
        matches = list(re.finditer(pattern, output))
        require(len(matches) == 1, "Missing/duplicate check: " + name)
        m = matches[0]
        end = output.index("'" + name + "'", m.start())
        signature = " ".join(output[m.start():end].split())
        ax = re.sub(r"\.\{[^{}]*\}", "", m.group("ax") or "")
        axioms = sorted({s.strip() for s in ax.split(",") if s.strip()})
        require(set(axioms) <= ALLOW, "Unexpected axiom: " + name)
        checks[name] = {"signature": signature, "axioms": axioms}
    return checks


def verify(package):
    print("START: AuthenticateSource", flush=True)
    package = Path(package).resolve()
    require(sha(package) == SOURCE_SHA, "Wrong source archive")
    work = Path(tempfile.mkdtemp(prefix="Paper_I_clean_", dir=Path.cwd()))
    logs = work / "Evidence"
    logs.mkdir()
    repo = work / "Paper_I_Lean_Source"
    report = {"status": "FAILED_OR_INCOMPLETE", "source_sha256": SOURCE_SHA,
              "lean_commit": LEAN_COMMIT, "modules": 0, "declarations": 0}
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME",
                "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS", "LAKE_CACHE_DIR",
                "LAKE_CONFIG", "LAKE_CACHE_KEY", "LAKE_CACHE_ARTIFACT_ENDPOINT",
                "LAKE_CACHE_REVISION_ENDPOINT"):
        env.pop(key, None)
    env.update(LAKE_ARTIFACT_CACHE="false", LAKE_RESTORE_ARTIFACTS="false",
               LAKE_CACHE_DIR=str(work / "EmptyArtifactCache"), LEAN_NUM_THREADS="1",
               NO_COLOR="1", LEAN_ABORT_ON_PANIC="1")
    (work / "EmptyArtifactCache").mkdir()

    def run(label, args, cwd=None):
        print("START:", label, flush=True)
        started = time.monotonic()
        stop = threading.Event()

        def heartbeat():
            while not stop.wait(30):
                print(f"RUNNING: {label} | elapsed {int(time.monotonic()-started)}s", flush=True)

        with (logs / (label + ".log")).open("w") as log:
            with subprocess.Popen(list(map(str, args)), cwd=cwd or repo, env=env,
                                  stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, bufsize=1,
                                  errors="replace") as p:
                monitor = threading.Thread(target=heartbeat, daemon=True)
                monitor.start()
                try:
                    for line in p.stdout:
                        print(line, end="", flush=True)
                        log.write(line)
                        log.flush()
                    code = p.wait()
                except BaseException:
                    if p.poll() is None:
                        p.terminate()
                        try:
                            p.wait(timeout=10)
                        except subprocess.TimeoutExpired:
                            p.kill()
                            p.wait()
                    raise
                finally:
                    stop.set()
                    monitor.join()
        require(code == 0, f"{label}: exit {code}")
        print("PASS:", label, flush=True)
        return (logs / (label + ".log")).read_text()

    try:
        require(sys.version_info >= (3, 11), "Python 3.11 or newer required")
        require(sys.platform.startswith("linux"), "Linux required by this verifier")
        for executable in ("git", "curl", "sh"):
            require(shutil.which(executable) is not None, "Missing executable: " + executable)
        print("PASS: Linux and required commands available", flush=True)
        print("START: ExtractAndVerifyManifest", flush=True)
        with zipfile.ZipFile(package) as z:
            prefix = "Paper_I_Lean_Source/"
            names = z.namelist()
            require(len(names) == len(set(names)) == 613, "ZIP inventory mismatch")
            for n in names:
                require(n.startswith(prefix) and not Path(n).is_absolute()
                        and ".." not in Path(n).parts, "Unsafe ZIP entry")
                require(".lake" not in Path(n).parts and not n.endswith(
                    (".olean", ".ilean", ".olean.private", ".olean.server")),
                    "Inherited compiled object")
            require(z.testzip() is None, "ZIP CRC failure")
            z.extractall(work)
        manifest = {}
        for line in (repo / "SHA256SUMS.txt").read_text().splitlines():
            digest, name = line.split("  ", 1)
            require(name not in manifest, "Duplicate manifest entry")
            manifest[name] = digest
        require(len(manifest) == 612, "Manifest count mismatch")
        require(set(manifest) | {"SHA256SUMS.txt"} == {
            p.relative_to(repo).as_posix() for p in repo.rglob("*") if p.is_file()},
            "Unexpected/missing source files")

        def check_sources():
            require(all(sha(repo / n) == h for n, h in manifest.items()),
                    "Source or configuration changed")
        check_sources()
        module_paths = {n for n in manifest if n.endswith(".lean")
                        and not n.startswith("verification/")}
        require(len(module_paths) == 603, "Module count mismatch")
        expected_objects = {str(Path(n).with_suffix(".olean")) for n in module_paths}
        report["source_files_authenticated"] = len(manifest)
        require(not (repo / ".lake").exists(), "Not a clean project")
        print("PASS: 612 authenticated source entries; 603 project modules; zero inherited project objects", flush=True)

        home = Path.home() / ".elan"
        env["ELAN_HOME"] = str(home)
        elan = home / "bin/elan"
        bin_dir = home / "toolchains/leanprover--lean4---v4.36.0/bin"
        lean, lake = bin_dir / "lean", bin_dir / "lake"
        if not lean.is_file() or not lake.is_file():
            if not elan.is_file():
                installer = work / "elan-init.sh"
                run("DownloadElan", ["curl", "-fsSL",
                    "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh",
                    "-o", installer], work)
                run("InstallElan", ["sh", installer, "-y", "--default-toolchain", "none"], work)
            run("InstallLean", [elan, "toolchain", "install", TOOLCHAIN], work)
        env["PATH"] = str(bin_dir) + os.pathsep + str(home / "bin") + os.pathsep + env["PATH"]
        require(run("LeanCommit", [lean, "--githash"]).strip() == LEAN_COMMIT, "Wrong Lean commit")
        pins = {p["name"]: p["rev"] for p in json.loads(
            (repo / "lake-manifest.json").read_text())["packages"]}

        def check_pins():
            for name, revision in pins.items():
                dep = repo / ".lake/packages" / name
                require(subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"],
                    text=True, env=env).strip() == revision, "Wrong pin: " + name)
                require(not subprocess.check_output(["git", "-C", str(dep), "status",
                    "--porcelain", "--untracked-files=no"], text=True, env=env).strip(),
                    "Modified dependency: " + name)
            check_sources()
        run("MathlibCache", [lake, "exe", "cache", "get"])
        check_pins()
        obj = repo / ".lake/build/lib/lean"
        require(not list(obj.rglob("*.olean")), "Project objects present before build")
        report["dependency_pins"] = pins
        report["project_objects_before_build"] = 0
        print("PASS: dependency pins authenticated; zero project objects before build", flush=True)
        run("CleanBuild", [lake, "--no-cache", "build"])
        check_pins()
        objects = {p.relative_to(obj).as_posix() for p in obj.rglob("*.olean")}
        report["modules"] = len(objects)
        require(objects == expected_objects, "Incomplete or unexpected compiled modules")
        (logs / "CompiledModules.json").write_text(json.dumps(
            {n: sha(obj / n) for n in sorted(objects)}, indent=2))
        probe = repo / "verification/RestoredReceipts93.lean"
        names = re.findall(r"(?m)^#check @(\S+)$", probe.read_text())
        require(len(names) == len(set(names)) == 38, "Declaration inventory mismatch")
        output = run("VerifyDeclarations", [lake, "env", lean, "-j1",
                     "-DwarningAsError=true", probe])
        checks = parse_checks(output, names)
        (logs / "DeclarationChecks.json").write_text(json.dumps(checks, indent=2, ensure_ascii=False))
        digest = hashlib.sha256(json.dumps(checks, sort_keys=True,
            separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()
        report.update(declarations=len(checks), declaration_sha256=digest)
        require(digest == CHECK_SHA, "Declaration signature/axiom comparison differs")
        check_pins()
        report["status"] = "PASS_CLEAN_SOURCE_BUILD_AND_38_DECLARATION_CHECKS"
        print("PASS: 603 clean-built modules; 38 exact declaration checks")
    except BaseException as e:
        report["error"] = str(e)
        print("INCOMPLETE:", e)
        raise
    finally:
        (logs / "Report.json").write_text(json.dumps(report, indent=2))
        bundle = work.parent / (work.name + "_Evidence.zip")
        with zipfile.ZipFile(bundle, "w", zipfile.ZIP_DEFLATED) as z:
            for p in sorted(logs.iterdir()):
                z.write(p, p.name)
            z.writestr("SHA256SUMS.txt", "".join(sha(p) + "  " + p.name + "\n"
                       for p in sorted(logs.iterdir())))
        print("FINAL STATUS:", report["status"])
        print("REPORT:", bundle, "SHA256:", sha(bundle), flush=True)
    return bundle


def main(argv=None):
    parser = argparse.ArgumentParser(description="Reproduce the Kural–Girstmair formalization from source on Linux.")
    parser.add_argument("source", type=Path, help="Kural–Girstmair release source ZIP")
    args = parser.parse_args(argv)
    verify(args.source)


if __name__ == "__main__":
    main()
