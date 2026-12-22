# Modular Units and Rademacher Weights: A Formally Verified Proof of Kural's and Girstmair's Conjectures

Formalization and reproducibility package

Author: Marlon Soto. Manuscript date: 15 December 2026.

## Evidence and reproduction
The historical R19 source archive (SHA-256 `f6e9d14ffa6820bb50053b2596be68feef294daeb8d50405ca19eda3bff630fc`) passed a fresh Linux build: 603/603 modules, 38/38 exact declaration checks, zero inherited project objects. `Evidence_R19.zip` is the untouched evidence archive (SHA-256 `3f38c621084d18b7e642a4693f930bedb62fd5b89e0945dd987ac786254c416c`). Its 10 internal checksums verify. The six earlier checker runs are distinct evidence. Their original logs and a sanitized receipt transcription are now supplied in `Historical_Multicheck_Evidence/`; their original raw export and executables are not bundled. `reproduce_all.py` regenerates an export and invokes all six tools. The unchanged runner passed a new historical-scope replay on 16 December 2026 against the restored original R19 clean build. See `Reproduction_2026-12-16/`.

The distribution source archive has SHA-256 `2545edf1627ebb5d74c281ca77a5438e988da32491c1f9475730693c370fd869`. Sixteen Lean files contain comment-only updates relative to R19. The distribution README title was subsequently updated without changing any Lean file. All other Lean files, the proof bodies and declaration names, configuration and dependency pins are unchanged. This exact distribution has NOT yet been rebuilt. The updated verifier authenticates it and checks the same expected 38-signature/axiom digest. The verifier was tested offline against the historical declaration log, not executed end-to-end on this distribution.

On Linux with Python 3.11+, git, curl and sh, from the extracted bundle directory:

```sh
python3 verify_paper_i.py Modular_Units_and_Rademacher_Weights_Lean.zip
```

Internet access is needed for pinned dependencies and toolchain installation. The verifier installs Elan if needed; review the script before execution. It may use the official Mathlib cache but starts with zero project objects. A successful run reports `PASS_CLEAN_SOURCE_BUILD_AND_38_DECLARATION_CHECKS` and generates a fresh evidence ZIP. The historical R19 evidence remains immutable.

## Complete multi-checker reproduction

On a disposable Linux x86-64 machine with Python 3.11+, git, curl and sh, run from the extracted package directory:

```sh
python3 reproduce_all.py
```

This installs/checks Lean 4.36.0 and authenticates the bundled exporter and six checker executables against the historical binary SHA-256 values **before** starting the long source build. It then invokes the source verifier, validates the successful build receipt and all 603 compiled object hashes, regenerates a unified proof export for the 36 historical named targets, and runs the six checkers sequentially on the same file. No private engine, GPU, custom executable or additional checker download is required if the exact pinned Linux toolchain is available. Toolchain documentation: https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/ and https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean . Exact recorded binary hashes are enforced; missing or differing tools stop the run. This is a local direct replay, not the sandboxed Lake comparator or a separate trusted challenge comparison.

For a new audit explicitly selecting all 38 final named declarations (including the two eta-translation declarations added after the historical campaign):

```sh
python3 reproduce_all.py --all-38
```

The expanded mode compiles a small temporary import wrapper, not a modification of the 603 mathematical modules. A new export may differ from the 793,655,575-byte historical export; the program reports byte equality or inequality explicitly. Each checker must return exit code zero, and the export hash must remain unchanged. Only then does the runner report `PASS_SIX_CHECKERS_36_HISTORICAL_TARGETS` or `PASS_SIX_CHECKERS_38_TARGETS`. A partial or unsuccessful run is not a pass. The raw regenerated export is retained on disk alongside a separately archived evidence report. Export generation and all checkers can be memory- and time-intensive; provision adequate RAM, disk and continuous runtime.

To check the executable hashes without building any proofs:

```sh
python3 reproduce_all.py --preflight
```

To avoid recompilation after a successful clean build of this distribution:

```sh
python3 reproduce_all.py --existing-repo /path/to/Paper_I_Lean_Source --build-evidence /path/to/clean_Evidence.zip
```

An original R19 working tree and corresponding authenticated R19 archive can also be reused by supplying `--source /path/to/Paper_I_Lean_Source_R19.zip`, the corresponding `--existing-repo` and the original R19 evidence ZIP. The dependency repositories and compiled dependencies must still be available. The private master recovery archive is **not** part of this publication package. A resumed run is not a fresh source build; it authenticates the recorded successful build. Use a fresh working copy, not an irreplaceable archive. No proof source is edited by the runner; the optional expanded mode uses and removes a temporary wrapper.

The historical evidence folder contains six byte-preserved checker logs, the original endpoint-check log, exporter log, a sanitized JSON transcription of the 31-row/36-target historical report, exact tool hashes, export digest, commands and Nanoda configuration. The source audit wrapper matches the original wrapper hash. The two additional final declarations had separate Lean receipt checks, not historical six-checker target checks. The original private 87-file audit archive was checksum-verified before selecting public evidence. The 186 records count 31 results across six checker runs, not 186 separate executions; the six checkers represent four implementation families. Historical log totals of roughly 89,600 checked declarations include dependencies.

**Validation limit:** Python syntax, CLI argument construction, historical evidence checksums, source inventory and correspondence were verified offline. The historical 36-target orchestration has now passed on the restored original R19 build. The optional 38-target wrapper remains untested, as does a fresh build of the exact comment-edited source distribution.

## Contents
- Manuscript PDF and standalone LaTeX (Appendix B: all 31 results / 38 declarations).
- Source-only Lean archive, updated verification scripts, historical clean-build evidence and historical multi-checker evidence.
- Statement correspondence JSON, source attribution inventory, documentation-change record, license and notices.
- Citation metadata and SHA256SUMS.txt.

The analytic scope is disclosed in the manuscript. No compact modular curve as a manifold or separate elliptic quotient-chart construction is claimed. No human peer-review verdict is claimed.

## Release status
Prepared for deposit; not yet published. Exact upstream revisions and pre-R19 modification history for vendored files are not independently established. Review the attribution notices before public release. No DOI has been assigned, and no repository URL is claimed. Software licensing does not determine the manuscript license.
