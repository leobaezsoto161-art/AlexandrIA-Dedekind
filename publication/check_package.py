"""Verify package bytes, nested manifests, module inventory, and historical receipt correspondence offline."""
from pathlib import Path
import hashlib, zipfile, json
if not __debug__:
    raise RuntimeError("Run without Python -O")
BASE = Path(__file__).resolve().parent
def sha(b): return hashlib.sha256(b).hexdigest()
def verify_manifest(text, read):
    entries = [line.split("  ", 1) for line in text.splitlines() if line]
    assert len({n for _, n in entries}) == len(entries)
    for digest, name in entries:
        assert sha(read(name)) == digest, name
    return len(entries)
print("PASS: outer package files", verify_manifest((BASE / "SHA256SUMS.txt").read_text(), lambda n: (BASE / n).read_bytes()))
with zipfile.ZipFile(BASE / "Modular_Units_and_Rademacher_Weights_Lean.zip") as z:
    assert z.testzip() is None
    p = "Paper_I_Lean_Source/"
    n = verify_manifest(z.read(p + "SHA256SUMS.txt").decode(), lambda n: z.read(p+n))
    assert n == 612
    lean = [x for x in z.namelist() if x.endswith(".lean")]
    assert len(lean) == 604 and len([x for x in lean if not x.startswith(p+"verification/")]) == 603
    assert not any("/.lake/" in x or x.endswith((".olean", ".ilean")) for x in z.namelist())
    print("PASS: 612 source manifest entries; 603 modules + 1 probe; no compiled objects")
with zipfile.ZipFile(BASE / "Evidence_R19.zip") as z:
    assert z.testzip() is None
    assert verify_manifest(z.read("SHA256SUMS.txt").decode(), z.read) == 10
    report = json.loads(z.read("Report.json")); checks = json.loads(z.read("DeclarationChecks.json"))
    assert report["status"] == "PASS_CLEAN_SOURCE_BUILD_AND_38_DECLARATION_CHECKS"
    assert (report["modules"], report["declarations"], report["project_objects_before_build"]) == (603,38,0)
    assert len(checks) == 38
    ledger = json.loads((BASE / "StatementCorrespondence.json").read_text())
    assert ledger["source_evidence_sha256"] == report["source_sha256"]
    assert ledger["release_source_sha256"] == sha((BASE / "Modular_Units_and_Rademacher_Weights_Lean.zip").read_bytes())
    assert len(ledger["rows"]) == 31
    mapped = {d["name"]: {"signature": d["signature"], "axioms": d["axioms"]} for row in ledger["rows"] for d in row["declarations"]}
    assert mapped == checks
    assert all(set(c["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for c in checks.values())
    print("PASS: 10 historical evidence checksums; all 31 rows map to 38 historical receipts")
hist = BASE / "Historical_Multicheck_Evidence"
verify_manifest((hist / "SHA256SUMS.txt").read_text(), lambda n: (hist / n).read_bytes())
h = json.loads((hist / "HistoricalAudit.json").read_text())
assert len(h["rows"]) == 31 and len(h["historical_named_targets"]) == 36
assert len(h["checker_receipts"]) == 6 and all(n == 31 for n in h["row_coverage"].values())
assert h["export_unchanged"] and h["original_export_bytes"] == 793655575
assert set(h["historical_named_targets"]) < set(mapped)
assert set(mapped) - set(h["historical_named_targets"]) == {"FinalProof.eta_add_one_48", "FinalProof.ExactLog.eta_log_T_56"}
for row in h["rows"]:
    rr = next(x for x in ledger["rows"] if x["result"] == row["result"])
    assert set(row["declarations"]) <= {x["name"] for x in rr["declarations"]}
    assert set(row["checker_results"]) == set(h["checker_receipts"]) and all(v == "PASS" for v in row["checker_results"].values())
for k, v in h["checker_receipts"].items():
    assert v["status"] == "PASS" and v["exit"] == 0
    assert v["export_sha256"] == h["original_export_sha256"]
    assert sha((hist / v["log"]).read_bytes()) == v["log_sha256"]
with zipfile.ZipFile(BASE / "Modular_Units_and_Rademacher_Weights_Lean.zip") as z:
    assert sha(z.read("Paper_I_Lean_Source/Audit91_Unified.lean")) == h["original_wrapper_sha256"]
print("PASS: historical six checker logs; 31 rows; 36 historical targets and 2 additional Lean-only receipt targets")
print("PASS_OFFLINE_INTEGRITY (not a new Lean build or checker replay)")
