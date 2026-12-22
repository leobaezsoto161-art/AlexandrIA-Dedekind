**Status update (16 December 2026):** the unchanged `reproduce_all.py` passed the historical 36-target replay on the restored original R19 build. Earlier statements below about an untested runner describe the pre-replay state. The separate convenience entry point and expanded 38-target mode were not exercised in the successful run. See `Reproduction_2026-12-16/README.md` for the precise scope.

# Optional supplementary kernel verification

Companion to Marlon Soto, *Modular Units and Rademacher Weights: A Formally Verified Proof of Kural's and Girstmair's Conjectures*.

This separate distribution is optional. It does not replace, edit or supersede the primary Lean publication or its source verifier. It contains no mathematical source archive, private research engine, saved project objects, or checker binaries. It reuses the existing public multi-checker runner and its historical evidence verbatim. The new entry point only permits an already completed build. The official Lean checker is included as a comparison alongside the paranoid mode and the four other executables (six executions, four implementation families).

## Requirements

Linux x86-64, Python 3.11+, git, curl, sh, sufficient memory and disk, and a continuous runtime. Keep the completed Lean working tree (including `.lake/packages` and `.lake/build/lib/lean`), exact source ZIP, and corresponding successful build evidence ZIP. These are produced or retained by the primary Lean reproduction workflow; this supplement will not run that workflow. The pinned Lean 4.36.0 toolchain includes the checker executables; the runner checks their recorded SHA-256 fingerprints before use. Internet access may be needed for toolchain installation. Review the scripts before execution.

## Run

Extract this ZIP into a separate directory. From that directory, run the following, replacing all three paths with those from the *same* completed Lean build:

```sh
python3 verify_other_kernels.py \
  --source /path/to/Modular_Units_and_Rademacher_Weights_Lean.zip \
  --existing-repo /path/to/Paper_I_Lean_Source \
  --build-evidence /path/to/clean_Evidence.zip
```

Use the actual source ZIP and new evidence from your build, not the historical evidence ZIP paired with a different source. The runner also accepts the original authenticated R19 source and corresponding R19 evidence if its completed working tree and pinned dependencies are available. No private recovery archive is required for a reader who has completed the primary build. If the compiled working tree is lost, this supplement cannot reconstruct it and will stop; the primary workflow is separate.

The default scope is 38 named declarations. For the exact historical 36-target list, add `--historical-36` to the command. Use a disposable copy of the completed working tree. The unchanged runner authenticates the input source, receipts, pins and 603 `.olean` files. In 38-target mode it temporarily creates and compiles an import-only wrapper in that working tree and removes its files at exit. It does not edit existing mathematical source files or intentionally rebuild the 603 modules. An abrupt process termination can leave the temporary wrapper behind; preserve the primary build separately. The 36-target mode uses the original existing wrapper.

The runner generates `Unified.ndjson`, executes the official Lean checker, Lean paranoid checker, Nanoda, Lean4Lean, Con-Leche and Con-Ron against that same export, and records exit codes, tool hashes, export hash and logs. It preserves the raw export in the output directory and writes a separate evidence ZIP. Retain both. Only an actual `PASS_SIX_CHECKERS_38_TARGETS` (or `PASS_SIX_CHECKERS_36_HISTORICAL_TARGETS` for the narrower mode) is a successful replay. Failure or interruption is not success. There is no automatic modification of mathematics or silent substitution of a different checker.

The files `reproduce_all.py` and `verify_paper_i.py` are unchanged support scripts, copied from the existing reproduction package. **Use `verify_other_kernels.py`, not the internal `reproduce_all.py` CLI**, whose original standalone interface also permits a fresh build. The supplementary entry point always supplies the existing-build arguments.

## Historical versus new evidence

* Historical R19 clean build: 603/603 modules and 38 exact declaration checks, from zero inherited project objects.
* Historical multi-checker audit: six successful invocations on 36 named targets, covering 31 manuscript rows; 186 row/checker records, not 186 independent executions. Included historical logs and sanitized audit record are not newly generated evidence. The original raw export is not included.
* The public distribution contains comment-only changes relative to R19 and is not itself recorded as independently rebuilt here. Its own successful build evidence must be used for replay.
* The expanded 38-target multi-checker path has not yet completed a runtime execution. This companion was validated offline for file integrity, Python syntax and mandatory existing-build CLI arguments, not by running the proof checkers. It is a reproduction tool, not a new verification certificate.

See the primary manuscript and `StatementCorrespondence.json` for statement coverage. This is a direct local checker replay, not the sandboxed Lake comparator or human peer review. The included software license applies only insofar as the author holds the rights; third-party tools retain their own licenses. See `THIRD_PARTY_NOTICES.md` for credit.
