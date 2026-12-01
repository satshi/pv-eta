# Verification record

Last updated: 2026-12-01.

## Continuous integration

Every push to `main` and every pull request runs the GitHub Actions workflow
`Lean verification` (`.github/workflows/lean.yml`) on a standard Ubuntu runner. It
fetches the prebuilt mathlib cache and runs `scripts/check.sh`, which builds the
library and then compiles `PVEta/Audit.lean` with warnings treated as errors.
The workflow passed on commit `85053e0`
([run 46428161760](https://github.com/satshi/pv-eta/actions/runs/46428161760)).
The Lean sources have not changed since that commit. The repository's Actions page
keeps the logs of every run.

## Local record

`build.txt` and `audit.txt` record a local run, on 2026-11-30, of the two steps of
`scripts/check.sh` on the same Lean sources.

- Machine: macOS 15.8.3 on x86-64.
- Lean 4.19.0, official release for `x86_64-apple-darwin` (commit `6caaee842e94`),
  selected by `lean-toolchain`.
- Dependencies: mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the other
  packages pinned in `lake-manifest.json`, obtained with `lake exe cache get`;
  modules not supplied by the prebuilt cache were compiled locally.
- Commands, in a fresh copy of the repository without a `.lake` directory:
  `lake build`, then `lake env lean -DwarningAsError=true PVEta/Audit.lean`, each
  run once in one piece.
- Result: `lake build` completed successfully, compiling all 19 `PVEta` modules and
  1477 mathlib modules; `build.txt` is its log, preceded by a line recording the
  system and Lean version. The axiom audit passed for 492 kernel-safe `PVEta`
  declarations; `audit.txt` is its complete output. Every printed principal result
  depends only on `propext`, `Classical.choice`, and `Quot.sound`;
  `choose_even_of_even_of_odd` uses only `propext` and `Quot.sound`.

## What the audit checks

The axiom audit examines every kernel-safe declaration under `PVEta`, including
auxiliary logical declarations. It collects their axioms in one traversal with a
shared set of visited constants, which yields the union of the per-declaration
axiom sets, and it fails if that union contains anything other than the three
standard axioms. Lean's unsafe compiler IR helpers are excluded: they are not
logical constants usable in safe proofs. The principal theorems' axiom lists are
also printed individually. Local theorem hypotheses are not axioms and remain
visible in the source and README. None of these checks is an independent
second-kernel verification.

## Checksums

`SHA256SUMS` lists the SHA-256 hashes of the tracked files of this revision, except
itself. Check them from the repository root with
`sha256sum -c verification/SHA256SUMS`.

## Earlier checks

An earlier local check of the same proofs, in a Linux virtual machine with mathlib
compiled from source, produced the same audit output. The original formalization was
checked on 2026-10-08 with the same Lean release and mathlib commit,
`lake build PVEta`, and the audit, which then covered 112 declarations. The remaining
Lean files were added on 2026-11-30. Earlier versions of this file in the Git history
describe each intermediate check.
