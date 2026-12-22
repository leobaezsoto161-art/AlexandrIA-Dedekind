# AlexandrIA — Dedekind sums

## Modular Units and Rademacher Weights: A Formally Verified Proof of Kural's and Girstmair's Conjectures

**Marlon Soto**

A research preprint and source-only Lean 4 formalization of results concerning Dedekind sums, modular units and Rademacher weights. The manuscript and its mathematical sources are preserved without alteration.

- [Read the manuscript (PDF)](Modular_Units_and_Rademacher_Weights.pdf)
- [Zenodo — updated publication and reproducibility evidence](https://zenodo.org/records/25512287)
- [Original version DOI: 10.5281/zenodo.25314065](https://doi.org/10.5281/zenodo.25314065)
- [Statement correspondence: manuscript results to formal declarations](publication/StatementCorrespondence.json)
- [December 21 reproducibility report](AlexandrIA_Paper_I_Reproducibility_Update_2026-12-21.md)

## Public-source reproducibility

On December 21, 2026 (Santo Domingo), an author-conducted reproduction downloaded the exact public Zenodo archive into a fresh Linux x86-64 environment provided by Modal. It completed in **49 minutes 22 seconds** with the original published launcher and verifiers unchanged.

| Gate | Recorded result |
| --- | --- |
| Inherited compiled project objects | 0 |
| Clean-compiled project modules | 603/603 |
| Exact Lean declaration checks | 38/38 |
| Manuscript results mapped to declarations | 31/31 |
| Supplementary checker executions | 6/6 PASS |
| Named targets in supplementary checker campaign | 36 |
| Pinned dependency revisions | 9 |
| Authenticated executable fingerprints | 7 |

The six supplementary executions (leanchecker, leanchecker-paranoid, Nanoda, Lean4Lean, Con-Leche, Con-Ron) represent four implementation families. The two additional declarations received primary Lean verification, not the 36-target supplementary campaign. The regenerated export was authenticated across the six executions. See the [complete run evidence](reproduction-2026-12-21/). Neither the raw large export nor compiled objects are distributed here.

Recorded final status:

```text
PASS_PUBLIC_SOURCE_603_MODULES_38_DECLARATIONS_SIX_CHECKERS_36_TARGETS
```

## Reproduce in one run

Use a fresh Linux x86-64 environment (Python 3.11+, git, curl, sh, internet access, and sufficient CPU, RAM, disk and uninterrupted runtime). The successful Modal run requested four physical CPU cores and 32 GiB RAM. Runtime varies by machine. Modal and Google Colab are not dependencies.

From a fresh checkout and working directory, run:

```sh
python3 -u 'Automatic_Colab_Reproduction_R1(2).py'
```

The historical filename is retained verbatim from Zenodo. This launcher downloads the original authenticated publication archive, installs and checks pinned dependencies, compiles the project from source, verifies 38 declarations, regenerates the export and executes all six supplementary checkers. For a genuinely fresh source build, use a new working directory with no prior launcher workspace; the launcher may reuse a completed authenticated build in an existing workspace.

Review the launcher before execution. All verification gates must pass; a partial build, successful preflight or historical evidence check is not a new full reproduction. The recorded 49-minute timing is not a guarantee for other hardware.

## Repository layout

- [Paper_I_Lean_Source/](Paper_I_Lean_Source/) — all 603 project modules plus the audit probe, exact dependency pins and original source manifest; extracted directly from the public source archive for convenient inspection.
- [publication/](publication/) — exact extracted publication package, including the manuscript LaTeX, correspondence ledger, verifier scripts, attribution inventory and historical evidence.
- [supplementary-kernels/](supplementary-kernels/) — exact extracted historical supplementary checker package.
- [reproduction-2026-12-21/](reproduction-2026-12-21/) — the successful public reproduction report, console log and authenticated receipts.
- [archives/](archives/) — the three original published ZIP files, preserved byte for byte.
- [ZENODO_SHA256SUMS.txt](ZENODO_SHA256SUMS.txt) — SHA-256 fingerprints of the six original Zenodo files.

The historical README files inside the original archives are preserved byte-for-byte for archival integrity. Their statements about pending public-source testing or publication status are historical, not current: the December 21 update supersedes that status. This repository README provides the current instructions.

## Authenticate the distribution

On Linux, from the repository root:

```sh
sha256sum -c ZENODO_SHA256SUMS.txt
(cd publication && python3 check_package.py)
(cd Paper_I_Lean_Source && sha256sum -c SHA256SUMS.txt)
```

The original publication archive has SHA-256:
```text
178e8e3c8d5b0c47170918a7381756a1ee2b78c9c564744583d8249885dca64f
```

These checks authenticate files; they are not substitutes for the full verification run.

## Research methodology and responsibility

Research conceived and directed by Marlon Soto, with substantial AI assistance from ChatGPT and Claude in mathematical exploration, proof development, calculations, formalization and manuscript preparation. The author assumes responsibility for the submitted work. Formal and computational verification are supporting scientific evidence, not a claim of independent human peer review or priority.

## Licensing and attribution

The manuscript and original documentation are licensed under CC BY 4.0, and original formalization and verification software under Apache 2.0, to the extent that the author holds the necessary rights. Third-party materials retain their respective copyrights and licenses. The Apache license does not relicense the manuscript or historical evidence. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), the attribution inventory and original in-source notices. Exact pre-R19 upstream provenance has not been independently established.

**AlexandrIA · E-INDEX · CALCULATE · TEST · BREAK · PROVE · NO NESTING**
