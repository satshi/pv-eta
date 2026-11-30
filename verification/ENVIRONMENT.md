# Verification record

Last updated: 2026-11-30.

## Continuous integration

Every push to `main` and every pull request runs the GitHub Actions workflow
`Lean verification` (`.github/workflows/lean.yml`) on a standard Ubuntu runner. It
fetches the prebuilt mathlib cache and runs `scripts/check.sh`, which builds the
library and then compiles `PVEta/Audit.lean` with warnings treated as errors.
The workflow passed on commit `8b16df0`
([run 46420685525](https://github.com/satshi/pv-eta/actions/runs/46420685525)).
The proofs have not changed since that commit; the only later change to a Lean
file is to the header comment of `PVEta/Statements.lean`. The repository's
Actions page keeps the logs of every run.

## Local record

`build.txt` and `audit.txt` record a local check of the same Lean sources.

- Lean 4.19.0, official Linux x86-64 release (commit `6caaee842e94`), in a Linux
  virtual machine on the maintainer's computer.
- mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the other dependencies
  pinned in `lake-manifest.json`, compiled from the pinned sources with the same
  Lean version; the prebuilt mathlib cache was not used.
- Every `PVEta` module was compiled from scratch with `lean -o`, in import order,
  followed by `lean -DwarningAsError=true PVEta/Audit.lean`. These are the two steps
  of `scripts/check.sh`, run without Lake. Because of a per-command time limit in
  that environment, `Audit.lean` was run in two parts, the global audit with the
  first half of its `#print axioms` lines and then the remaining lines; `audit.txt`
  concatenates the two outputs in file order. The workflow above runs the file in
  one piece.
- Result: every module compiled, and the axiom audit passed for 492 kernel-safe
  `PVEta` declarations. Every printed principal result depends only on `propext`,
  `Classical.choice`, and `Quot.sound`; `choose_even_of_even_of_odd` uses only
  `propext` and `Quot.sound`.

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

The original formalization was checked on 2026-10-08 with the same Lean release
and mathlib commit, `lake build PVEta`, and the audit, which then covered 112
declarations. The remaining Lean files were added on 2026-11-30. Earlier versions
of this file in the Git history describe each intermediate check.
