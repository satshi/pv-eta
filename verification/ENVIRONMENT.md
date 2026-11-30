# Local verification record

Current verification date: 2026-11-30.

- Lean: 4.19.0, official Linux x86-64 release (commit `6caaee842e94`), run in a Linux
  virtual machine on the maintainer's computer.
- mathlib: `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its `.olean` files, and those of
  the other pinned dependencies, were compiled from the pinned sources on the
  maintainer's macOS machine with the same Lean version; the prebuilt mathlib cache was
  not used.
- Command: every `PVEta` module was compiled from scratch with `lean -o`, in import
  order, against these dependencies, followed by
  `lean -DwarningAsError=true PVEta/Audit.lean`. These are the two steps of
  `scripts/check.sh`, run without Lake. Each command in this virtual machine is limited
  to about three minutes, which the audit file now exceeds, so it was run as two parts
  in parallel: the first part is the file up to the middle of its `#print axioms`
  lines, including the global audit; the second part imports `PVEta` and contains the
  remaining lines. `audit.txt` is the concatenated output, in the order of the file.
- Result: every module compiled, and the axiom audit passed for 492 kernel-safe
  `PVEta` declarations. Every printed principal result depends only on
  `propext`, `Classical.choice`, and `Quot.sound`;
  `choose_even_of_even_of_odd` uses only `propext` and `Quot.sound`.

`build.txt` lists the compiled modules and `audit.txt` contains the audit output. The
axiom audit examines every kernel-safe declaration under `PVEta`, including auxiliary
logical declarations. It collects their axioms in one traversal with a shared set of
visited constants, which yields the union of the per-declaration axiom sets, and it fails
if that union contains anything other than the three standard axioms. Lean's unsafe
compiler IR helpers are excluded: they are not logical constants usable in safe proofs.
The principal theorems' axiom lists are also printed individually. Local theorem
hypotheses are not axioms and remain visible in the source and README.

The previous revision (433 declarations, before `Zeta.lean`) was checked in the same
virtual machine, with the audit file run in one piece. The revision before it
(430 declarations, before `binomialRegulator_pfaffian_primed` and
the one-traversal audit) passed `bash scripts/check.sh` on the maintainer's macOS
machine on the same date, with the per-declaration audit then in use. Earlier
revisions also passed on a standard GitHub Actions runner on 2026-11-30 (workflow
`Lean verification`; see the repository's Actions page, which keeps the logs). None of
these runs is an independent second-kernel verification.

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

## Massless products with the kernel omitted (2026-11-30)

`Primed.lean` formalizes Proposition 5.2: equation (5.10) for the primed product, the
limit (5.11) of `∫_0^1 B_M dt/t - 2 log M`, the modulus limit (5.9) with the constant
(5.12) for the binomial regulators, and, for a `J`-paired nonzero spectrum, the phase and
modulus limits of the primed Pfaffian. The file is imported from `PVEta.lean`;
`Audit.lean` and `Statements.lean` cover its principal results. `Audit.lean` now
collects axioms in one traversal, as described at the top of this file; the printed
axiom lists are unchanged. No previously existing proof was changed. The manuscript's
Appendix A and the README were updated and the PDF rebuilt. `build.txt`, `audit.txt`,
and `SHA256SUMS` record the check described at the top of this file.

## The zeta-regularized determinant (2026-11-30)

`Zeta.lean` formalizes Proposition 3.4, assuming Weyl-type summability and a bound
`|Q(t)| ≤ C t^β` on `(0, 1]` with `β > 0`: the Mellin identity
`∫_0^∞ t^{s-1} K(t) dt = Γ(s) ζ_{D²}(s)`, the continuation of `ζ_{D²}` given by the first
line of (3.34), holomorphic on `Re s > -β` off the ray `[1/2, ∞)`, the second line of
(3.34) on the strip `-β < Re s < 1/2`, the derivative `ζ'_{D²}(0) = ∫_0^∞ Q(t) dt/t` for
every holomorphic continuation that agrees with the series on a right half-plane, the
identity `𝒩 = (det_ζ D²)^{1/2}` of (3.33), and the corresponding form of the limit of
Theorem 3.1 for the binomial regulators. The file is imported from `PVEta.lean`;
`Audit.lean` and `Statements.lean` cover its principal results. No previously existing
proof was changed. The manuscript's Appendix A and the README were updated and the PDF
rebuilt. `build.txt`, `audit.txt`, and `SHA256SUMS` record the check described at the
top of this file.
