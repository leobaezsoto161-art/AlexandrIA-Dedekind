# Supplementary checker reproduction — 16 December 2026

The existing historical-scope runner executed successfully in a fresh Linux x86-64 Colab environment after restoring and authenticating the 603 compiled project objects from the original independent R19 clean-source build. The nine pinned dependency repositories and seven exporter/checker executable fingerprints were authenticated. All 38 original declaration receipts were rechecked. The runner regenerated the proof export and ran all six checkers on the same export. All returned exit code zero. The new evidence ZIP is byte-preserved; its inner manifest has nine verified entries. The checker report agrees with the outer final receipt. The six executions represent four implementation families; 186 row-coverage records mean 31 manuscript rows across six executions, not 186 independent checker invocations.

- Named historical targets: 36; manuscript rows: 31. The two additional named eta-translation declarations have separate primary Lean receipts; the expanded 38-target checker mode has not been run.
- Original R19 clean-source build and supplementary replay are distinct operations. The replay restored compiled objects rather than recompiling all modules.
- The public source distribution contains previously documented comment-only changes relative to R19 and has not itself been clean-built. No new proof or source edits were made in this packaging step.
- The replay is a direct checker execution, not a sandboxed comparator or a human peer-review verdict.
- The raw regenerated export is not bundled. Its SHA-256 and size are recorded in `Reproduction_Summary.json`; retain it separately if available. No publicly hosted URL or DOI has yet been assigned.

## Reproduction
Use the unchanged `reproduce_all.py` with the historical default target set. For a completed authenticated build, supply `--source`, `--existing-repo`, and `--build-evidence`. See the main README for full instructions. On the exact original R19 build this route passed on 16 December 2026. On the comment-edited public source distribution the fresh-build route remains to be tested. The public online download launcher can only be finalized and tested after actual stable download URLs exist.
