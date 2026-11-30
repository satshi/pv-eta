# Local verification record

Current verification date: 2026-11-30.

- Lean: 4.19.0, official release installed with elan, on the maintainer's macOS machine.
- mathlib: `c44e0c8ee63ca166450922a373c7409c5d26b00b`, compiled locally from this
  pinned source (the prebuilt mathlib cache was not used).
- Command: `bash scripts/check.sh`, that is, `lake build` followed by
  `lake env lean -DwarningAsError=true PVEta/Audit.lean`.
- Result: the build succeeded and the axiom audit passed for 408 kernel-safe
  `PVEta` declarations. Every printed principal result depends only on
  `propext`, `Classical.choice`, and `Quot.sound`;
  `choose_even_of_even_of_odd` uses only `propext` and `Quot.sound`.

`build.txt` and `audit.txt` contain the successful local command output. The
axiom audit examines every kernel-safe declaration under `PVEta`, including
auxiliary logical declarations. Lean's unsafe compiler IR helpers are excluded:
they are not logical constants usable in safe proofs. The principal theorems'
axiom lists are also printed individually. Local theorem hypotheses are not
axioms and remain visible in the source and README.

This record is of a local Lean check. The same build and dependency audit
also passed on a standard GitHub Actions runner on 2026-11-30 (workflow
`Lean verification`; see the repository's Actions page, which keeps the logs).
Neither run is an independent second-kernel verification.

## Earlier verification of 2026-10-08

The original formalization (before `Symmetric.lean`, `PaperChecks.lean`,
`NonVacuity.lean`, and `Statements.lean` were added) was checked with the
official Lean 4.19.0 Linux x86-64 release, commit `6caaee842e94`, the same
mathlib commit, `lake build PVEta`, and the same audit command. The audit then
covered 112 declarations. The compatibility measure described next applied to
that run only.

## Authoring-runtime compatibility

The authoring environment exposed `/proc/self/exe` but not `/proc/<pid>/exe`.
The official Lean 4.19 binaries consequently failed to locate their own
installation. A small local `LD_PRELOAD` wrapper redirected only `readlink`
queries for the current process's own `/proc/<pid>/exe` to `/proc/self/exe`.
Its full source is `runtime-proc-self.c` in this directory.

This wrapper did not alter the Lean executable, theorem statements, proof terms,
or kernel routines. It was an environment compatibility measure and is not
used by `scripts/check.sh` or by the GitHub workflow. Ordinary Linux installations
do not need it. The local build used the wrapper through the invoking process's
environment; the project files contain no dependency on that local path.

## Combined source distribution

The repository packaging was updated on 2026-10-08 to include the English
manuscript in `paper/`, a paper build script, and the expanded README and Git
ignore rules. The Lean source files, toolchain, dependency manifest, and Lean
verification script are unchanged from the checked version recorded above.
`SHA256SUMS` records the files in this combined distribution. The bundled paper
source and PDF were copied unchanged from the existing manuscript artifacts.

## Revision of 2026-11-30

`.gitignore` now excludes `.lake/`, `paper/build/`, and OS files, and the
previously listed but missing `.gitattributes` and
`.github/workflows/lean.yml` were added.

Four Lean files were added and imported from `PVEta.lean`: `Symmetric.lean` and
`PaperChecks.lean` (checks of explicit formulas in the manuscript),
`NonVacuity.lean` (satisfiability of the hypotheses, including an example with
`η_heat = 1`), and `Statements.lean` (the README statements, pinned against the
code). `Audit.lean` prints the axioms of the new principal results. The
previously existing Lean files, the toolchain, the dependency manifest, and
`scripts/check.sh` are unchanged.

The manuscript was revised (notation, and Appendix A on the scope of the Lean
formalization) and its PDF rebuilt; the README was updated accordingly.
`build.txt` and `audit.txt` are the output of the 2026-11-30 check above, and
`SHA256SUMS` was regenerated. The GitHub workflow then ran successfully on the
pushed revision.

## Weyl and Bismut–Freed form (2026-11-30)

`WeylBF.lean` derives `SpectralHypotheses` from Weyl-type summability
`∑|λ_k|^{-s} < ∞` and a Bismut–Freed-type bound `|T(t)| ≤ C t^α`, given vanishing
odd regulator moments. `BinomialMoments.lean` proves the binomial moment identity
for every `N` and the resulting main theorem for even-order binomial regulators.
Both are imported from `PVEta.lean`; `Audit.lean` and `Statements.lean` cover the
new principal results. No previously existing proof was changed. `build.txt`,
`audit.txt`, and `SHA256SUMS` record the check of this revision described at the
top of this file.

## The spectral eta function (2026-11-30)

`EtaFunction.lean` formalizes Lemma 2.2 of the manuscript from the same Weyl- and
Bismut–Freed-type inputs: the eta series agrees with its Mellin representation for
`Re s > s₀`, the Mellin representation is holomorphic for `Re s > -1 - 2α`, its value
at `0` is `η_heat`, and every holomorphic continuation of the series to that
half-plane takes this value at `0`. The file is imported from `PVEta.lean`;
`Audit.lean` and `Statements.lean` cover its principal results. No previously
existing proof was changed. `build.txt`, `audit.txt`, and `SHA256SUMS` record the
check of this revision described at the top of this file.

## Negative physical mass and zero modes (2026-11-30)

`NegativeMass.lean` formalizes the phase part of Theorem 5.1 of the manuscript. The
negative-mass factor (5.1) is reduced to an auxiliary positive-scale regulator with
weights `c_j sgn(μ_j)/2`; the zero-mode factor (5.7) contributes the phase `-1`; the
phase limit `exp(-iπ(η + h))` of (5.2) and the half-lift limit with `h = 2d`
corresponding to (5.3) are proved, both from `SpectralHypotheses` and from the
Weyl- and Bismut–Freed-type inputs with the continued eta function. The file is
imported from `PVEta.lean`; `Audit.lean` and `Statements.lean` cover its principal
results. No previously existing proof was changed. The manuscript's Appendix A and
the README were updated and the PDF rebuilt. `build.txt`, `audit.txt`, and
`SHA256SUMS` record the check of this revision described at the top of this file.

## The modulus and Pfaffians (2026-11-30)

`Modulus.lean` formalizes the modulus argument of Section 3: Frullani's identity
(3.25), the heat representation (3.26) of `log|Z_M|` with its absolute majorant from
Weyl-type summability and vanishing even moments, Lemma 3.3 for every odd power below
the number of vanishing moments, and, given a heat-trace expansion with `Q(t)/t`
integrable, the modulus limit (3.29)–(3.30) and the full limit (3.5) of Theorem 3.1 for
the unnormalized product. `Pfaffian.lean` formalizes the Pfaffian identities of Section 4
on a complex inner product space with an antiunitary `J`, `J² = -1`: skew-symmetry of
`ω` and `A_m`, equation (4.6), `Pf(ω) = 1` on an orthonormal list `e₁, Je₁, …`, the
eigenspace ratio `g_M(λ)^d`, and, for a `J`-paired spectrum, `P_M² = Z_M` and the limit
(4.4). Both files are imported from `PVEta.lean`; `Audit.lean` and `Statements.lean`
cover their principal results. No previously existing proof was changed. The
manuscript's Appendix A and the README were updated and the PDF rebuilt. `build.txt`,
`audit.txt`, and `SHA256SUMS` record the check of this revision described at the top of
this file.
