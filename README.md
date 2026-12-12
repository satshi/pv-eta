# Pauli–Villars phases and the eta invariant

[![Lean verification](https://github.com/satshi/pv-eta/actions/workflows/lean.yml/badge.svg)](https://github.com/satshi/pv-eta/actions/workflows/lean.yml)

The English manuscript *Finite Pauli–Villars Products and the Eta Invariant*,
together with a Lean 4 formalization of its analytic convergence arguments: the
phase, the modulus, and the spectral part of the Pfaffian construction.

- [Read the paper (PDF)](paper/pv_eta_invariant_en.pdf).
- [Edit the paper (LaTeX)](paper/pv_eta_invariant_en.tex).
- [Read the main formal theorem](PVEta/Product.lean).
- First version on Hexagon at [hexagon:2612.00040v1](https://hexagonmath.org/2612.00040v1).
- The manuscript cites the tagged version [`v1.1`](https://github.com/satshi/pv-eta/tree/v1.1)
  of this repository.

The formal result relates a **normalized, eigenvalue-wise grouped
Pauli–Villars product** to a heat-defined eta invariant.

The code proves the scalar arctangent identity, the regulator-kernel estimates,
the exchange of a spectral sum with an integral, convergence of the real phase
lift, and convergence of the corresponding infinite product. It also derives
the hypotheses of that theorem from Weyl- and Bismut–Freed-type bounds, proves
the modulus limit and the full limit of the unnormalized product, and proves the
Pfaffian identities of Section 4. It is a companion
to the expository manuscript *Finite Pauli–Villars Products and the Eta Invariant*.
It is not a claim of a new geometric eta-invariant theorem.

**Scope:** the main theorem is proved in two forms: under four explicit
hypotheses (nonzero eigenvalues and three summability and integrability
conditions), and under the two analytic inputs
those hypotheses come from, Weyl-type summability $\sum_k|\lambda_k|^{-s}<\infty$
and a Bismut–Freed-type bound $|T(t)|\le Ct^\alpha$. From the same two inputs it
proves Lemma 2.2 of the manuscript: the spectral eta series continues
holomorphically to $\mathrm{Re}\,s>-1-2\alpha$ and its value at $0$ is the heat
expression $\eta_{\mathrm{heat}}$. It also proves the phase part of Theorem 5.1:
negative physical mass, with zero modes allowed. Given in addition a heat-trace
expansion $K(t)=\sum_m a_mt^{-(m+1/2)}+Q(t)$ with $Q(t)/t$ integrable, it proves the
full limit (3.5) of Theorem 3.1, including the modulus $\mathcal N$, and the
corresponding Pfaffian limit of Theorem 4.1. It does **not** formalize the construction of a
Dirac operator or the proofs that a Dirac operator satisfies these two inputs
(Weyl's law and the Bismut–Freed theorem).
In particular, this repository is not a complete formalization of Witten's
fermion partition-function construction.

## Repository layout

| Path | Contents |
| --- | --- |
| `paper/pv_eta_invariant_en.tex` | Self-contained English manuscript, with its bibliography |
| `paper/pv_eta_invariant_en.pdf` | Precompiled manuscript, intentionally tracked in Git |
| `PVEta/` | Lean definitions, lemmas, and main theorems; `PaperChecks.lean` and `Symmetric.lean` check explicit formulas of the manuscript; `NonVacuity.lean` shows the hypotheses are satisfiable; `WeylBF.lean` and `BinomialMoments.lean` derive them from Weyl- and Bismut–Freed-type bounds; `EtaFunction.lean` proves Lemma 2.2, $\eta_D(0)=\eta_{\mathrm{heat}}$; `NegativeMass.lean` proves the phase part of Theorem 5.1 (negative mass and zero modes); `Modulus.lean` proves the modulus limit and the full limit of Theorem 3.1; `Pfaffian.lean` proves the Pfaffian identities and limit of Theorem 4.1; `Zeta.lean` proves Proposition 3.4 (the zeta-regularized determinant); `Primed.lean` proves the modulus of Proposition 5.2 (massless products with the kernel omitted); `Statements.lean` pins the principal quoted statements; `Audit.lean` audits axioms |
| `PVEta.lean` | Entry point importing the formalization |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean and dependency configuration |
| `scripts/check.sh` | Lean build and axiom-dependency checks |
| `scripts/build-paper.sh` | Two-pass pdfLaTeX build |
| `.github/workflows/lean.yml` | GitHub Actions workflow for Lean verification |
| `verification/` | Recorded verification output and source-file checksums |
| `.gitignore`, `.gitattributes` | Generated-file exclusions and text-file settings |
| `LICENSE`, `paper/LICENSE` | Apache License 2.0 for the code; CC BY 4.0 for the manuscript |

Run commands below from the repository root. The Lean files remain at the root
so Lake and the Lean editor extension recognize the project immediately.
`paper/build/` and `.lake/` are created locally and excluded from Git. LaTeX
intermediate files are also ignored; the supplied paper PDF is not ignored.

## Build the paper

The PDF is included, so compilation is optional. To rebuild it, install
pdfLaTeX and the packages used in the source: Latin Modern, the AMS packages,
mathtools, geometry, microtype, booktabs, fancyhdr, xcolor, hyperref, and bookmark.
A standard TeX Live or MacTeX installation with these packages is sufficient.
No external bibliography database, figures, BibTeX, or shell escape is needed.

```sh
./scripts/build-paper.sh
```

The result is `paper/build/pv_eta_invariant_en.pdf`. The script keeps the
versioned PDF in `paper/` intact. After reviewing a rebuilt PDF, update the
versioned copy when preparing a new revision:

```sh
cp paper/build/pv_eta_invariant_en.pdf paper/pv_eta_invariant_en.pdf
```

The manuscript presents the ordinary mathematical argument. Its Appendix A
summarizes the narrower Lean verification boundary, which is documented in
detail below.

## Build and check the Lean formalization

Install [elan](https://lean-lang.org/install/) and Git, then run from the
repository root:

```sh
lake exe cache get
lake build
./scripts/check.sh
```

The initial cache download can be substantial. Subsequent builds are incremental.
No Python, LaTeX, or GPU is needed to check the proofs.

The project pins:

- Lean **4.19.0**, through `lean-toolchain`;
- mathlib commit **`c44e0c8ee63ca166450922a373c7409c5d26b00b`** (tag `v4.19.0`);
- transitive dependencies through `lake-manifest.json`.

Commit the manifest. Do not run `lake update` merely to reproduce the recorded
build: dependency updates should be deliberate and separately checked.

## Main statement

Notation: the manuscript indexes the PV terms by $0\le j\le N$, with the
physical term at $j=0$. In Lean, `Regulator` stores only the regulator terms,
indexed by `Fin N`; index `j` there corresponds to $j+1$ in the manuscript.

Let the nonzero real eigenvalues, counted with their **full complex
multiplicity**, be a sequence `λ : ℕ → ℝ`. Write

$$
T(t)=\sum_k\lambda_k e^{-t\lambda_k^2},\qquad
A(t)=\sum_k|\lambda_k|e^{-t\lambda_k^2},\qquad t>0.
$$

A `Regulator` consists of finitely many positive scales $b_j$ and real weights
$c_j$ with $\sum_jc_j=-1$. The physical weight $+1$ at mass zero is omitted from
this list. Define

$$
H_M(t)=\sum_jc_j\int_0^{b_jM}e^{-tu^2}\,du,\qquad
\theta_M(x)=\sum_jc_j\arctan\frac{b_jM}{x}.
$$

`SpectralHypotheses λ R.kernel` requires:

1. $\lambda_k\ne0$ for every $k$;
2. $\sum_k|\lambda_k|e^{-t\lambda_k^2}<\infty$ for every $t>0$;
3. $\int_0^\infty|H_M(t)|A(t)\,dt<\infty$ for **every $M>0$**;
4. $\int_0^\infty t^{-1/2}|T(t)|\,dt<\infty$.

These are hypotheses in the theorem's type, not hidden global axioms. In
particular, condition 3 is the **grouped** absolute majorant; the individual
regulator terms need not be summable over the spectrum.

Define the real number

$$
\eta_{\mathrm{heat}}=
\frac1{\sqrt\pi}\int_0^\infty t^{-1/2}T(t)\,dt.
$$

The code proves absolute summability of $\sum_k\theta_M(\lambda_k)$ and

$$
\Theta_M:=\sum_k\theta_M(\lambda_k)
=\int_0^\infty H_M(t)T(t)\,dt,
\qquad
\lim_{M\to+\infty}\Theta_M=-\frac\pi2\eta_{\mathrm{heat}}.
$$

The limit is along **real masses**, not merely along an integer subsequence.
For integer weights, put

$$
g_M(x)=\prod_j\left(1+i\frac{b_jM}{x}\right)^{c_j}.
$$

The main product theorem is

$$
\lim_{M\to+\infty}\prod_k\frac{g_M(\lambda_k)}{|g_M(\lambda_k)|}
=\exp\!\left(-\frac{i\pi}{2}\eta_{\mathrm{heat}}\right).
$$

Search for **`PVEta.Regulator.tendsto_normalized_product`** in
[`PVEta/Product.lean`](PVEta/Product.lean). The finite-mass product exists in
Lean's order-independent `HasProd` sense. This theorem concerns the phase only;
the unnormalized product and its modulus are treated in
[`PVEta/Modulus.lean`](PVEta/Modulus.lean), described below.

### Weyl and Bismut–Freed form

For nonzero eigenvalues, conditions 2–4 follow from two standard inputs.
Suppose that $Q\ge1$ odd
regulator moments vanish, $\sum_jc_jb_j^{2q+1}=0$ for $q<Q$, and that

$$
\sum_k|\lambda_k|^{-s}<\infty\quad(0<s<2Q+1),\qquad
|T(t)|\le Ct^{\alpha}\quad(0<t\le1,\ \alpha>-\tfrac12).
$$

Then `SpectralHypotheses` holds (`Regulator.spectralHypotheses_of_weyl_bf`). The
proof shows $|H_M(t)|\le K_Mt^Q$ near $t=0$, equation (3.18) of the manuscript,
and $A(t)\le C't^{-(1+s)/2}$, and splits the time integrals at a point $t_0>0$.
For the binomial regulator of even order $N=2r$, the moments
$\sum_{j=0}^N(-1)^j\binom Nj j^k$ vanish for $k<N$ (`altMoment_eq_zero`), so
$Q=r$ and the condition on $s$ reads $0<s<N+1$. Search for
**`PVEta.binomialRegulator_tendsto_of_weyl_bf`** in
[`PVEta/BinomialMoments.lean`](PVEta/BinomialMoments.lean); the order-four case is
`orderFour_tendsto_of_weyl_bf`, which needs $0<s<5$.

For a Dirac operator on a closed $n$-manifold, Weyl's law gives the first input
for every $s>n$, and the Bismut–Freed theorem gives the second with
$\alpha=1/2$; an even $N>n$, as in the manuscript, therefore suffices. These two
facts about Dirac operators are not formalized.

### The spectral eta function

`etaSeries` is the spectral eta function
$\eta(s)=\sum_k\lambda_k(\lambda_k^2)^{-(s+1)/2}=\sum_k\mathrm{sgn}(\lambda_k)|\lambda_k|^{-s}$
(`etaSeries_term_ofReal`), and `etaMellin` is its Mellin representation
$\Gamma(\tfrac{s+1}2)^{-1}\int_0^\infty t^{(s-1)/2}T(t)\,dt$. Under the same two
inputs, with $\sum_k|\lambda_k|^{-s_0}<\infty$:

- `etaMellin_eq_etaSeries`: the two agree for $\mathrm{Re}\,s>s_0$;
- `etaMellin_differentiableOn`: `etaMellin` is holomorphic on
  $\mathrm{Re}\,s>-1-2\alpha$, which is $\mathrm{Re}\,s>-2$ for $\alpha=1/2$;
- `etaMellin_zero`: its value at $0$ is $\eta_{\mathrm{heat}}$;
- `eq_etaHeat_of_continuation`: by the identity theorem, **every** holomorphic
  continuation of the series to that half-plane takes the value
  $\eta_{\mathrm{heat}}$ at $0$. This is the formal content of
  $\eta_D(0)=\eta_{\mathrm{heat}}$.

`binomialRegulator_tendsto_spectralEta` combines this with the product theorem:
the normalized PV product tends to $\exp(-i\pi\eta_D(0)/2)$, where $\eta_D(0)$ is
the value at $0$ of any such continuation, and that value is real.

### Negative physical mass and zero modes

Theorem 5.1 of the manuscript uses masses $\mu_jM$ with $\mu_j=2j-1$, so the
physical mass is $-M$, and the factor of an eigenvalue $x$ is
`negMassFactor N M x` $=\prod_{j=0}^N(x+i\mu_jM)^{c_j}$, equation (5.1).
Because $\arctan$ is odd, its normalized value for $x\ne0$ is
$e^{2i\widetilde\Theta}$, where $\widetilde\Theta$ is the angle of an auxiliary
regulator `negMassRegulator N` with positive scales $|\mu_j|$ and weights
$c_j\mathrm{sgn}(\mu_j)/2$ (`normalize_negMassFactor`). These weights sum to
$-1$, and the auxiliary kernel is $\widetilde H_M/2$ in the notation of (5.4), so the
whole theory above applies to it. A zero eigenvalue contributes the phase $-1$
(`normalize_negMassFactor_zero`, from (5.7)).

- `negMass_tendsto`: with $h$ zero modes, the normalized product tends to
  $\exp[-i\pi(\eta_{\mathrm{heat}}+h)]$, equation (5.2);
- `negMass_tendsto_halfPhase`: for $h=2d$, the product of $d$ zero-mode factors
  and the half lift $e^{i\widetilde\Theta}$ tends to
  $\exp[-i\pi(\eta_{\mathrm{heat}}+h)/2]$, the right-hand side of (5.3);
- `shifted_moment`, `negMassRegulator_odd_moment`: $\sum_jc_j\mu_j^k=0$ for $k<N$,
  so for $N=2r$ the auxiliary regulator has $r$ vanishing odd moments;
- `negMass_tendsto_spectralEta`: under the Weyl and Bismut–Freed inputs with
  $0<s_0<N+1$, the limit is $\exp[-i\pi(\eta_D(0)+h)]$ with $\eta_D(0)$ the
  continued eta function at $0$.

Only the phase is treated here; the modulus of the massive product is not
formalized. For the Pfaffian ratio $W^{\mathrm{Maj}}_M$ the half lift above is the
spectral side; the eigenspace identities of Section 4 are described below.

### The modulus and the unnormalized product

`Modulus.lean` follows Section 3.3. With $B_M(t)=1+\sum_jc_je^{-tb_j^2M^2}$ and
$K(t)=\sum_ke^{-t\lambda_k^2}$:

- `frullani`: Frullani's identity (3.25),
  $\int_0^\infty e^{-tx^2}(1-e^{-ta})\,dt/t=\log(1+a/x^2)$;
- `Regulator.hasSum_logModulus`, `Regulator.modulus_integrable_of_weyl`: equation (3.26),
  $\sum_\lambda\log|g_M(\lambda)|=-\tfrac12\int_0^\infty B_M(t)K(t)\,dt/t$, absolutely
  convergent when $P$ even moments vanish and $\sum_k|\lambda_k|^{-s}<\infty$ with
  $0<s<2P$; here $B_M(t)=O(t^P)$ at zero (`Regulator.abs_heatB_le_pow`);
- `Regulator.integral_heatB_rpow`: Lemma 3.3,
  $\int_0^\infty t^{-1-p/2}B_M(t)\,dt=0$ for odd $p$. The proof writes $B_M$ as a
  combination of Taylor remainders of $e^{-x}$ and uses only scaling, with no
  analytic continuation of the gamma function;
- `Regulator.tendsto_logModulus`: equations (3.29)–(3.30). If
  $K(t)=\sum_{m\le r}a_mt^{-(m+1/2)}+Q(t)$ with $Q(t)/t$ integrable (`heatS`), then
  $\log|Z_M|\to-\tfrac12\int_0^\infty Q(t)\,dt/t$;
- `Regulator.groupedFactor_eq_exp`, `Regulator.hasProd_groupedFactor`: the unnormalized
  product $Z_M=\prod_\lambda g_M(\lambda)$ converges, with value
  $\exp(\sum\log|g_M|+i\Theta_M)$;
- `Regulator.tendsto_product`, `binomialRegulator_tendsto_product`: **Theorem 3.1,
  equation (3.5)**, $Z_M\to\mathcal N\,e^{-i\pi\eta/2}$ with
  $\mathcal N=\exp(-\tfrac12\int_0^\infty Q(t)\,dt/t)$. For the binomial regulator of
  even order $N$ and an operator in odd dimension $n<N$, the inputs are (W) with
  $0<s<N$, (BF), and the heat-trace expansion.

The trace-class statement and Fredholm determinant (3.4) are not formalized.

### The zeta-regularized determinant

`Zeta.lean` follows Proposition 3.4. Let $\zeta_{D^2}(s)=\sum_k(\lambda_k^2)^{-s}$
(`zetaSeries`) and $Q=K-S$ (`heatQ`), and assume $|Q(t)|\le Ct^\beta$ on $(0,1]$ for
some $\beta>0$; the proof in the manuscript has $\beta=1/2$.

- `mellin_heatK`: $\int_0^\infty t^{s-1}K(t)\,dt=\Gamma(s)\zeta_{D^2}(s)$ for
  $\mathrm{Re}\,s>s_0/2$, where $\sum_k|\lambda_k|^{-s_0}<\infty$;
- `zetaCont`, `differentiableOn_zetaCont`, `zetaCont_eq_zetaSeries`: the first line of
  (3.34) divided by $\Gamma(s)$,
  $\Gamma(s)^{-1}\bigl(\int_0^1t^{s-1}Q\,dt+\sum_{m\le r}a_m/(s-m-\tfrac12)
  +\int_1^\infty t^{s-1}K\,dt\bigr)$, is holomorphic on $\mathrm{Re}\,s>-\beta$
  off the ray $[\tfrac12,\infty)$ (`zetaDomain`) and equals $\zeta_{D^2}$ for large
  $\mathrm{Re}\,s$;
- `zetaParts_eq_mellin_heatQ`, `gamma_mul_zetaCont`: the second line of (3.34),
  $\Gamma(s)\zeta_{D^2}(s)=\int_0^\infty t^{s-1}Q(t)\,dt$ on
  $-\beta<\mathrm{Re}\,s<\tfrac12$;
- `deriv_zeta_zero`: if $G$ is holomorphic on `zetaDomain β` and equals $\zeta_{D^2}$
  on some right half-plane, then $G'(0)=\int_0^\infty Q(t)\,dt/t$. The proof uses the
  identity theorem and $1/\Gamma(s)=s+O(s^2)$; `exists_zeta_continuation` shows that
  such a $G$ exists;
- `modulus_eq_sqrt_det_zeta`: **Proposition 3.4, equation (3.33)**,
  $\mathcal N=(\det_\zeta D^2)^{1/2}$ with $\det_\zeta D^2=\exp(-\zeta_{D^2}'(0))$;
- `binomialRegulator_tendsto_det_zeta`: Theorem 3.1 in this form,
  $Z_M\to(\det_\zeta D^2)^{1/2}e^{-i\pi\eta/2}$. The integrability of $Q(t)/t$ is
  derived from the bound on $Q$ (`integrable_heatQ_div`).

### Pfaffians

`Pfaffian.lean` follows Section 4.

- `Quaternionic`: an antiunitary $J$ with $J^2=-1$, condition (4.1), on a complex
  inner product space. `Quaternionic.omega_swap` and `Quaternionic.formA_swap`: the forms
  $\omega(u,v)=\langle Ju,v\rangle$ and $A_m(u,v)=\omega(u,(D+im)v)$ of (4.2) are
  skew-symmetric, using (4.5).
- `pfaffian`: the Pfaffian of $(A(v_a,v_b))$ for an ordered list $v$, by expansion along
  the first entry. `Quaternionic.pfaffian_formA`: on eigenvectors of $D$,
  $\mathrm{Pf}(A_m)=(\lambda+im)^d\,\mathrm{Pf}(\omega)$, equation (4.6).
- `Quaternionic.pfaffian_omega_quatList`: on an orthonormal list
  $e_1,Je_1,\dots,e_d,Je_d$, $\mathrm{Pf}(\omega)=1$.
  `Quaternionic.pfaffian_ratio_quatList`: the PV combination of Pfaffians on such an
  eigenspace is $g_M(\lambda)^d$; $\mathrm{Pf}(\omega)$ cancels because $\sum c_j=0$.
- `binomialRegulator_pfaffian`: list each $J$-pair of eigenvalues once, so that the full
  spectrum is `pairSpectrum`. The regularized Pfaffian $P_M=\prod_kg_M(\lambda_k)$,
  equation (4.7), satisfies $P_M^2=Z_M$, (4.3), and
  $P_M\to\mathcal N^{1/2}e^{-i\pi\eta/4}$, (4.4), with $\mathcal N$ and $\eta$ those of
  the full spectrum.

Not formalized: the decomposition of the Hilbert space into eigenspaces of $D$, and
the existence of an orthonormal basis $e_1,Je_1,\dots$ in each eigenspace.

### Massless products with the kernel omitted

`Primed.lean` follows Proposition 5.2. Here the eigenvalue sequence lists the nonzero
spectrum and $h$ is the dimension of the kernel, so that $K(t)=h+\sum_ke^{-t\lambda_k^2}$.
The phase limit (5.8) is the main theorem. For the modulus, `heatQprimed` is
$\widetilde Q(t)=K(t)-h-S(t)+h\mathbf 1_{(0,1]}(t)$, and `Regulator.betaConst` is
$\beta=\int_0^1b(u)\,du/u+\int_1^\infty(b(u)-1)\,du/u$ with $b=B_1$.

- `Regulator.hasSum_logModulus_primed`: equation (5.10),
  $\log|Z'_M|=-\tfrac12\int_0^\infty B_M\widetilde Q\,dt/t+\tfrac h2\int_0^1B_M\,dt/t$;
- `Regulator.tendsto_integral_heatB_div`: equation (5.11),
  $\int_0^1B_M(t)\,dt/t-2\log M\to\beta$;
- `binomialRegulator_tendsto_primed`: equation (5.9),
  $M^{-h}|Z'_M|\to C_N(D)=\exp(-\tfrac12\int_0^\infty\widetilde Q\,dt/t+\tfrac h2\beta)$,
  equation (5.12), when $\widetilde Q(t)/t$ is integrable;
- `binomialRegulator_pfaffian_primed`: for a $J$-paired nonzero spectrum and $h=2d$,
  the primed Pfaffian has phase limit $e^{-i\pi\eta/4}$ and
  $M^{-h/2}|P'_M|\to C_N(D)^{1/2}$.

## What the proof actually checks

| Component | Formal status | Main declarations |
| --- | --- | --- |
| Scalar Laplace–arctangent identity, including either sign of the eigenvalue | Proved using Fubini and the fundamental theorem of calculus | `scalar_arctan_identity` |
| Gaussian kernel bound and large-mass limit | Proved for the concrete kernel | `Regulator.kernel_bound`, `Regulator.tendsto_kernel` |
| Exchange of the spectral sum and heat integral | Proved from conditions 2–3 | `Regulator.hasSum_angle` |
| Absolute convergence of the arctangent series | Proved | `Regulator.summable_abs_angle` |
| Limit of the real phase lift | Proved from conditions 1–4 | `Regulator.tendsto_phaseLift` |
| Identification with normalized complex PV factors | Proved | `normalize_groupedFactor` |
| Infinite product and its eta-phase limit | Proved | `Regulator.hasProd_normalized`, `Regulator.tendsto_normalized_product` |
| Binomial weights sum to zero, including the physical weight | Proved for every positive regulator order | `coefficient_sum` |
| First three nonconstant moments for the order-four regulator | Proved | `orderFour_moments` |
| Half-lift limit and its square | Proved algebraically/analytically | `Regulator.tendsto_halfPhase`, `unitPhase_half_sq` |
| Explicit formulas of the manuscript: (3.7), the constant $2^N-1$ in (3.22), $\Gamma(-1/2)$ and $\Gamma(-3/2)$ in (3.31)–(3.32), evenness of the negative weights (Section 4), the zero-mode factor (5.7) | Proved | `orderFour_groupedFactor`, `binomialRegulator_bound`, `gamma_neg_half`, `gamma_neg_three_halves`, `choose_even_of_even_of_odd`, `zeroMode_factor`, `zeroMode_product_pos` |
| Symmetric spectrum: $T=0$, $\eta_{\mathrm{heat}}=0$, and $\Theta_M=0$ at every mass (Section 6.2) | Proved, with no summability assumption | `heatTrace_eq_zero_of_symmetric`, `etaHeat_eq_zero_of_symmetric`, `Regulator.phaseLift_eq_zero_of_symmetric` |
| $\sum_k 1/\lvert\lambda_k\rvert<\infty$ implies conditions 2–3 for every regulator (nonzero eigenvalues assumed) | Proved | `spectralHypotheses_of_summable_inv` |
| The four hypotheses are satisfiable, also with $\eta_{\mathrm{heat}}\ne0$ | Proved for $\lbrace\pm2^{m+1}\rbrace$ ($\eta_{\mathrm{heat}}=0$, limit $1$) and $\lbrace1\rbrace\cup\lbrace\pm2^{m+1}\rbrace$ ($\eta_{\mathrm{heat}}=1$, limit $e^{-i\pi/2}$) | `pairedSpectrum_hypotheses`, `shiftedSpectrum_hypotheses`, `etaHeat_shiftedSpectrum`, `orderFour_shiftedSpectrum_phase` |
| Weyl-type summability $\sum_k\lvert\lambda_k\rvert^{-s}<\infty$ and $Q$ vanishing odd moments imply conditions 2–3 for nonzero eigenvalues, via $\lvert H_M(t)\rvert\le K_Mt^Q$ | Proved for $0<s<2Q+1$ | `Regulator.abs_kernel_le_pow`, `Regulator.absolute_integrable_of_weyl`, `summable_abs_mode_of_weyl` |
| Bismut–Freed-type bound $\lvert T(t)\rvert\le Ct^\alpha$ on $(0,1]$ implies condition 4 | Proved for $\alpha>-1/2$ | `eta_integrable_of_weyl_bf` |
| Main theorem from these two inputs | Proved for every regulator with vanishing odd moments, every even-order binomial regulator, and `orderFour` | `Regulator.tendsto_normalized_product_of_weyl_bf`, `binomialRegulator_tendsto_of_weyl_bf`, `orderFour_tendsto_of_weyl_bf` |
| Binomial moments $\sum_{j=0}^N(-1)^j\binom Nj j^k=0$ for $k<N$ | Proved for every $N$ | `altMoment_eq_zero`, `binomialRegulator_odd_moment` |
| Weyl's law for a Dirac operator | **Not formalized** | External spectral analysis |
| Bismut–Freed small-time estimate for a Dirac operator | **Not formalized** | External geometric analysis |
| Heat eta equals analytically continued spectral eta at zero (Lemma 2.2), from the same two inputs | Proved; continuation to $\mathrm{Re}\,s>-1-2\alpha$, unique by the identity theorem | `etaMellin_eq_etaSeries`, `etaMellin_differentiableOn`, `etaMellin_zero`, `eq_etaHeat_of_continuation`, `binomialRegulator_tendsto_spectralEta` |
| Negative physical mass with $h$ zero modes (Theorem 5.1, phase part): phase limit $\exp[-i\pi(\eta+h)]$, and the half lift with $h=2d$ | Proved, both from conditions 1–4 and from the Weyl and Bismut–Freed inputs | `normalize_negMassFactor`, `normalize_negMassFactor_zero`, `negMass_tendsto`, `negMass_tendsto_halfPhase`, `negMass_tendsto_spectralEta` |
| Frullani identity and $\log\lvert Z_M\rvert=-\tfrac12\int B_MK\,dt/t$, (3.25)–(3.26) | Proved; absolute convergence from (W) and vanishing even moments | `frullani`, `Regulator.hasSum_logModulus`, `Regulator.modulus_integrable_of_weyl` |
| Vanishing heat moments (Lemma 3.3) | Proved for every odd $p$ below the number of vanishing moments | `integral_rpow_mul_one_add_sum_exp`, `Regulator.integral_heatB_rpow` |
| Modulus limit $\lvert Z_M\rvert\to\mathcal N$ and full limit $Z_M\to\mathcal N e^{-i\pi\eta/2}$ (Theorem 3.1, (3.5), (3.30)) | Proved, given a heat-trace expansion with $Q(t)/t$ integrable | `Regulator.tendsto_logModulus`, `Regulator.tendsto_product`, `Regulator.tendsto_norm_product`, `binomialRegulator_tendsto_product` |
| Zeta-regularized determinant (Proposition 3.4, (3.33)–(3.34)): continuation of $\zeta_{D^2}$, $\zeta_{D^2}'(0)=\int_0^\infty Q\,dt/t$, $\mathcal N=(\det_\zeta D^2)^{1/2}$ | Proved, given (W) and $\lvert Q(t)\rvert\le Ct^\beta$ on $(0,1]$ with $\beta>0$; any continuation agreeing with $\zeta_{D^2}$ on a right half-plane has the same derivative at $0$ | `mellin_heatK`, `zetaParts_eq_mellin_heatQ`, `deriv_zeta_zero`, `exists_zeta_continuation`, `modulus_eq_sqrt_det_zeta`, `binomialRegulator_tendsto_det_zeta` |
| Pfaffian identities (4.2), (4.5), (4.6), $\mathrm{Pf}(\omega)=1$, eigenspace ratio $g_M(\lambda)^d$ | Proved on a complex inner product space | `Quaternionic.omega_swap`, `Quaternionic.formA_swap`, `Quaternionic.pfaffian_formA`, `Quaternionic.pfaffian_omega_quatList`, `Quaternionic.pfaffian_ratio_quatList` |
| Pfaffian limit (Theorem 4.1, (4.3)–(4.4)) | Proved for a $J$-paired spectrum | `binomialRegulator_pfaffian` |
| Massless products with the kernel omitted (Proposition 5.2): $M^{-h}\lvert Z'_M\rvert\to C_N(D)$, (5.9)–(5.12), and the primed Pfaffian | Proved, given the heat-trace expansion with $\widetilde Q(t)/t$ integrable | `Regulator.hasSum_logModulus_primed`, `Regulator.tendsto_integral_heatB_div`, `binomialRegulator_tendsto_primed`, `binomialRegulator_pfaffian_primed` |
| Trace class and Fredholm determinant (3.4); convergence of the unnormalized negative-mass product (Theorem 5.1) | **Not formalized** | |
| Eigenspace decomposition and quaternionic bases for a Dirac operator; determinant lines, boundaries | **Not formalized** | External geometry |

The limit of $H_M$ and its uniform bound are conclusions, not assumptions:

$$
H_M(t)\longrightarrow-\frac{\sqrt\pi}{2\sqrt t},\qquad
|H_M(t)|\le\left(\sum_j|c_j|\right)\frac{\sqrt\pi}{2\sqrt t}.
$$

Thus the theorem does more than apply dominated convergence to a limit supplied
as an axiom. Conversely, the explicit input assumptions still require proof for
any intended Dirac operator.

The two spectra in `NonVacuity.lean` are toy examples. The condition
$\sum_k1/|\lambda_k|<\infty$ fails for a Dirac operator in any dimension
$n\ge1$, so they do not replace the Weyl and Bismut–Freed input. Their role is
to show that the hypotheses are consistent, including with $\eta_{\mathrm{heat}}\ne0$,
and to fix the sign convention on a case computable by hand: a single unpaired
eigenvalue $+1$ gives the limit $e^{-i\pi/2}$.

## Relation to the geometric paper

For an invertible geometric Dirac operator on a closed odd-dimensional manifold,
the usual route to the hypotheses is:

- the Weyl estimate gives $\sum_k|\lambda_k|^{-s}<\infty$ for every $s>n$;
- the Bismut–Freed estimate gives $T(t)=O(t^{1/2})$;
- cancellation of the binomial moments turns these two bounds into conditions
  2–4; condition 1, $\lambda_k\ne0$, holds because the operator is invertible;
- the Mellin representation identifies $\eta_{\mathrm{heat}}$ with $\eta_D(0)$.

The third and fourth steps are formalized (see *Weyl and Bismut–Freed form* and
*The spectral eta function* above). The first two are discussed in the
[manuscript](paper/pv_eta_invariant_en.pdf) and the references below; this
repository leaves them outside the Lean boundary. No geometric theorem is
silently imported through a custom `axiom` declaration.

`binomialRegulator N hN` implements the nonphysical weights
$c_j=(-1)^j\binom Nj$, $1\le j\le N$, with scales $b_j=j$.
The constructor only checks the normalization of the weights; the cancellation
of the moments of degree $<N$ is `altMoment_eq_zero`. The geometric application
chooses even $N>\dim Y$.

`orderFour` gives the weights $(-4,6,-4,1)$ and scales $(1,2,3,4)$. For $x\ne0$
its grouped factor equals the familiar expression (`orderFour_groupedFactor`)

$$
\frac{x(x+2iM)^6(x+4iM)}{(x+iM)^4(x+3iM)^4}.
$$

### Majorana and other dimensions

The formal analytic theorem does not mention dimension. It applies whenever the
listed spectral hypotheses hold.

The code also proves

$$
e^{i\Theta_M/2}\longrightarrow e^{-i\pi\eta_{\mathrm{heat}}/4},
\qquad (e^{i\Theta_M/2})^2=e^{i\Theta_M}.
$$

This is a statement about a specified real half lift. `Pfaffian.lean` connects it
with Pfaffians: for a $J$-paired spectrum the regularized Pfaffian has phase
lift $\Theta_M/2$ of the full spectrum, its square is $Z_M$, and on each eigenspace
the PV combination of Pfaffians is $g_M(\lambda)^d$. The decomposition of an actual
Dirac operator into such eigenspaces is not formalized. A principal square root of
the determinant is not substituted for a Pfaffian.

Zero modes are excluded from the massless theorem; a primed spectrum may be
used after removing them. With negative physical mass, zero modes are included:
each contributes the phase $-1$, and the phase limit is
$\exp[-i\pi(\eta_{\mathrm{heat}}+h)]$ (`negMass_tendsto`). For the massless primed product,
the modulus grows like $M^h$, and $M^{-h}|Z'_M|\to C_N(D)$ is proved in `Primed.lean`.
The convergence of the unnormalized negative-mass product is not formalized; the
manuscript does not assert a massive modulus limit.

## Trust and verification

The project contains no `sorry`, `admit`, custom `axiom`, or `native_decide`
proofs. `PVEta/Audit.lean` audits every kernel-safe declaration in the `PVEta` namespace and
prints the axiom dependencies of the principal results. The audit collects the axioms of
all these declarations in one traversal with a shared set of visited constants, which
yields the union of their axiom sets, and fails if that union contains anything else.
`PVEta/Statements.lean` restates, in unfolded form, the main definitions, the
hypotheses, and the principal theorems quoted in this README; if one of these
statements changes, that file stops compiling. The other declarations named in
this README are checked by the build and the axiom audit but are not restated
there.
The recorded dependencies are the standard Lean foundations:
`propext`, `Classical.choice`, and `Quot.sound`.

`./scripts/check.sh` builds the library, checks the audit file with warnings
regarded as errors, and verifies this allowed axiom list. It does not rely on
searching source text alone to detect missing proofs. The recorded local build
and audit output are in [`verification/`](verification/); `build.txt` lists
the modules compiled in the recorded run.

Axiom auditing does **not** audit the meaning of a theorem or remove its local
hypotheses. Review `SpectralHypotheses` and the actual theorem signatures before
citing the result. The GitHub Actions workflow reruns the build and the axiom
audit on every push to `main` and on every pull request; the badge at the top
of this file shows the result of the latest run.

This repository was written with AI assistance and checked by Lean. Kernel
checking establishes the formal implications; mathematical review is still
needed to assess their correspondence with the intended geometric statement.

In summary:

> The spectral convergence arguments of the manuscript are formally verified in
> Lean: the phase limit $\exp(-i\pi\eta_D(0)/2)$ for the analytically continued eta
> function, the negative-mass phase $\exp[-i\pi(\eta_D(0)+h)]$ with $h$ zero modes,
> the full limit $Z_M\to\mathcal N e^{-i\pi\eta/2}$ with $\mathcal N=(\det_\zeta D^2)^{1/2}$,
> and the Pfaffian limit for a
> $J$-paired spectrum. They assume Weyl-type summability of the spectrum, a
> Bismut–Freed-type small-time bound on the heat trace and, for the modulus, a
> heat-trace expansion; these inputs are not formalized for Dirac operators.

## References

The full bibliography, with publication details, is in the manuscript. The works
most closely related to the formalization are:

- E. Witten, *Fermion Path Integrals and Topological Phases*, Rev. Mod. Phys.
  **88** (2016), 035001, [arXiv:1508.04715](https://arxiv.org/abs/1508.04715),
  especially §2.1.3.
- E. Witten and K. Yonekura, *Anomaly Inflow and the η-Invariant*, in *Memorial
  Volume for Shoucheng Zhang*, World Scientific, 2021, pp. 283–352,
  [arXiv:1909.08775](https://arxiv.org/abs/1909.08775).
- J.-M. Bismut and D. S. Freed, *The Analysis of Elliptic Families II: Dirac
  Operators, Eta Invariants, and the Holonomy Theorem*, Commun. Math. Phys.
  **107** (1986), 103–163,
  [doi:10.1007/BF01206955](https://doi.org/10.1007/BF01206955).
- R. Ponge, *A New Proof of the Local Regularity of the Eta Invariant of a Dirac
  Operator*, J. Geom. Phys. **56** (2006), 1654–1665,
  [arXiv:math/0411123](https://arxiv.org/abs/math/0411123).
- X. Dai and D. S. Freed, *η-Invariants and Determinant Lines*, J. Math. Phys.
  **35** (1994), 5155–5194,
  [arXiv:hep-th/9405012](https://arxiv.org/abs/hep-th/9405012).
- D. S. Freed and G. W. Moore, *Setting the Quantum Integrand of M-Theory*,
  Commun. Math. Phys. **263** (2006), 89–132,
  [arXiv:hep-th/0409135](https://arxiv.org/abs/hep-th/0409135).
- The mathlib Community, *The Lean Mathematical Library*, in *Proceedings of the
  9th ACM SIGPLAN International Conference on Certified Programs and Proofs
  (CPP 2020)*, 367–381,
  [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).

The Lean code is an explicit formalization of the stated conditional analytic
results; these references are not claimed to contain this exact Lean theorem.

## License

Copyright © 2026 Satoshi Yamaguchi.

- The manuscript in `paper/` (`pv_eta_invariant_en.tex` and
  `pv_eta_invariant_en.pdf`) is licensed under the
  [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/);
  see [`paper/LICENSE`](paper/LICENSE).
- Everything else in this repository, including the Lean code, scripts, and
  documentation, is licensed under the
  [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0);
  see [`LICENSE`](LICENSE).

mathlib and the other dependencies fetched by Lake are distributed under their
own licenses.
