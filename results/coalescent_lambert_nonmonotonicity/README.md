# Exact Post-Gelation Monotonicity Phase Diagram for Multidimensional Lambert–Euler Inversion

The spectral threshold determines the minimal fixed point for every finite, nonnegative, nonzero, irreducible matrix $V$ with positive weights $\alpha$. For $M=V\operatorname{diag}(\alpha)$ and $t>0$, the limit of Picard iteration from zero is all ones when $t\rho(M)\le 1$ and lies in $(0,1)^k$ when $t\rho(M)>1$. The Lean comparison theorem uses a supplied interior fixed point at the earlier time. In [`LambertRegion.theorem1_supercritical`](CoalescentLambert/Region.lean), the spectral threshold supplies this fixed point throughout the supercritical interval. The comparison concerns extinction probabilities and the coordinates $\alpha_i s_i$. We reserve the non-gel mass interpretation for the symmetric coalescent.

For the Picard limit $s$, put $y_i=t\alpha_i s_i$. Lean proves membership and uniqueness in the closed spectral region. The vector $y$ solves the Lambert–Euler equations and is the only positive solution $z$ with $\rho(V\operatorname{diag}(z))\le 1$. [Lance Skarada’s earlier paper](https://github.com/lskarada/lambert-euler-monotonicity/blob/41fec4e85ecb1bec670cc7c1f267448ba20ce076/paper/main.tex#L85) and [Lemma 0 in the manuscript](https://github.com/lskarada/math-proofs/blob/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/coalescent_lambert_nonmonotonicity/PROOF.md#L25) already give this result for general irreducible $V$.

In the bipartite model, the critical ratio separates strict decrease from an interval of increase. At the critical time with the ratio held fixed, the first two time derivatives of $y_1$ vanish and the third derivative is strictly negative. Both the spectral statement and these higher derivatives extend the [earlier Lean package](https://github.com/lskarada/math-proofs/tree/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/coalescent_lambert_nonmonotonicity).

[The author’s standalone Lean development](https://github.com/lskarada/lambert-euler-monotonicity/blob/41fec4e85ecb1bec670cc7c1f267448ba20ce076/lean/Challenge.lean) includes the earlier fixed-point comparison and decay results. [Kovchegov, Otto and Yambartsev, Proposition 3.4 and Corollary 3.5](https://arxiv.org/pdf/1702.07764#page=15) describe the bipartite branch and product bound. [Kovchegov and Otto, Lemmas 2.7 and 4.2](https://arxiv.org/pdf/2107.13162) give related decay and monotonicity results. [Aravinda et al., §3](https://arxiv.org/pdf/2409.06910v4#page=7) discuss the critical ratio and an example with two turning points. The phase diagram here distinguishes three regimes.

Google DeepMind’s [formalization of Hoogendijk, Kryven and Schenone](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2401.12844/Papers/arxiv_2401_12844/GelationCorollaries.lean#L533-L589) proves the Poisson extinction threshold, including equality and strict subunit probabilities for every type above the threshold. It allows an irreducible matrix without assuming symmetry. [PaperLib](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Probability/BranchingProcess/MultitypeProgeny.lean#L1317-L1411) uses the Perron root and iterates the offspring generating function from zero. This package works directly with the Picard limit and complex eigenvalues. It uses a rescaling at each positive solution to prove uniqueness in the closed spectral region.

For symmetric kernels, [Kovchegov and Otto, Theorem 1.1, Corollary 2.6 and Lemma 2.7](https://arxiv.org/pdf/2107.13162) give uniqueness in the region, the transition for the minimal solution and decay of $y(t)/t$ at infinity. [Aravinda et al., Theorem 4.1](https://arxiv.org/pdf/2409.06910v4#page=9) assumes positive regularity. The bipartite mean matrix is irreducible but has period two, so no power is entrywise positive. The Lean proof identifies the minimal fixed point directly in this case.

The supercritical argument uses the comparison from [Bollobás, Janson and Riordan, Lemma 5.13 and Remark 5.14](https://arxiv.org/pdf/math/0504589#page=35). For $r=t\rho(M)>1$, scale the modulus of an eigenvector for an eigenvalue of modulus $\rho(M)$ by $(r-1)/r$ after normalizing its largest coordinate to one. This bounds survival from below, or equivalently extinction from above. Their setting uses a symmetric kernel. The finite matrix argument here only needs entrywise nonnegativity for the bound and irreducibility to propagate strictness.

At gelation the limit theorem concerns derivatives taken on the open post-gelation interval as $t$ approaches the endpoint from above. It does not assert differentiability of a total Lean function at the endpoint.

- **Statement specification (275 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (13 modules under [`CoalescentLambert/`](CoalescentLambert/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

### Definitions (`LambertEuler.*`)
- **General multi-type branching model:** `IsNonnegMatrix`, `IsIrreducibleNonzero`, `weightedMatrix` ($M = V \operatorname{diag}(\alpha)$), `bpMap` ($\varphi_i(t, s) = \exp(-t \sum_j M_{ij}(1 - s_j))$), `picardIter` ($x^{(0)} = 0$, $x^{(n+1)} = \varphi(t, x^{(n)})$), and `minimalFixedPoint` (the coordinatewise limit of `picardIter M t`).
- **Bipartite Lambert–Euler system:** `bipartiteV` ($\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$), `bipartiteAlpha` ($(\gamma, 1)$), `tGel` ($T_{\mathrm{gel}}(\gamma) = 1/\sqrt{\gamma}$), `psi` ($\psi_t(y) = t e^{\gamma t (e^{y - t} - 1)}$), `gFun` ($g_t(y) = \psi_t(y) - y$), `y2` (unique root in $(0, t)$ for $t > T_{\mathrm{gel}}$), `y1` ($\gamma t e^{y_2(t) - t}$), and analytic derivatives `y1Deriv`, `y2Deriv`.
- **Exact one-variable phase boundary:** `tParam` ($t(u) = \frac{u^2 - 3u + 1}{u(u - 2)}$), `gammaParam` ($\gamma(u) = \frac{u^2(u - 2)}{u^2 - 3u + 1}$), `HParam` ($\mathcal{H}(u) = u(1 - e^{-(u - 3)/(u - 2)}) - \ln(u^2 - 3u + 1)$), `criticalRoot u` (the equation $\mathcal{H}(u)=0$ together with $4<u<5$), `uCrit` (unique root $u_c \in (4, 5)$ of `HParam`), `gammaCrit` ($\gamma_c = \gamma(u_c)$), and `tCrit` ($t_c = t(u_c)$).

### Main Theorems (`Challenge.lean`)

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `LambertEuler.theorem1_irreducible` | For $0<t_1<t_2$ and an interior fixed point $s_1$ at $t_1$, the minimal fixed point at $t_2$ lies strictly below $s_1$ in each coordinate. The same comparison holds for positive weighted coordinates and their sum. Each minimal coordinate tends to zero at infinity. |
| `LambertEuler.lambert_spectral_dichotomy` | For the irreducible nonzero model above, all eigenvalues $z$ of $M$ satisfy $t\lVert z\rVert\le 1$ precisely on the all-ones side. An eigenvalue with $t\lVert z\rVert>1$ puts every coordinate strictly between zero and one. |
| `LambertEuler.lambert_region_unique` | For every $t>0$, Picard iteration from zero converges to $s$. The vector $y$ with coordinates $y_i=t\alpha_i s_i$ is the unique positive Lambert–Euler solution satisfying $\rho(V\operatorname{diag}(y))\le 1$. |
| `LambertEuler.bipartite_LE_unique` | For $\gamma > 0$ and $t > T_{\mathrm{gel}}(\gamma)$, $(y_1(\gamma, t), y_2(\gamma, t))$ is the unique solution of the bipartite Lambert–Euler system in $(0, \gamma t) \times (0, t)$. |
| `LambertEuler.bipartite_y_is_minimalFixedPoint` | Connects Theorem 2 to Theorem 1: $(y_1(\gamma, t)/(\gamma t), y_2(\gamma, t)/t)$ equals `minimalFixedPoint` for `bipartiteV`, `bipartiteAlpha γ`. |
| `LambertEuler.y2_strictAntiOn` | For every $\gamma \ge 1$, $y_2(\gamma, t)$ is strictly decreasing on $(T_{\mathrm{gel}}(\gamma), \infty)$. |
| `LambertEuler.tendsto_y1Deriv_y2Deriv_tGel` | Limits of the derivatives from above: $y_1'(\gamma, t) \to \frac{\gamma(\sqrt{\gamma} - 3)}{\sqrt{\gamma} + 1}$ and $y_2'(\gamma, t) \to -\frac{3\sqrt{\gamma} - 1}{\sqrt{\gamma} + 1}$ as $t \downarrow T_{\mathrm{gel}}(\gamma)$. |
| `LambertEuler.uCrit_spec` | $u_c \in (4, 5)$ is the unique zero of $\mathcal{H}(u)$ on $[4, \infty)$. |
| `LambertEuler.gammaCrit_bounds` | Rigorous rational enclosure $32/5 < \gamma_c < 75/11 < 9$ (numerically $\gamma_c \approx 6.6356205479$). |
| `LambertEuler.theorem2_regime1_strict_lt` | **Regime I ($1 \le \gamma < \gamma_c$):** $y_1'(\gamma, t) < 0$ everywhere and $y_1$ is strictly decreasing on $(T_{\mathrm{gel}}, \infty)$. |
| `LambertEuler.theorem2_regime1_critical` | **Critical boundary ($\gamma = \gamma_c$):** $y_1'(\gamma_c, t_c) = 0$, $y_1'(\gamma_c, t) < 0$ for $t \neq t_c$, and $y_1$ is strictly decreasing on $(T_{\mathrm{gel}}, \infty)$. |
| `LambertEuler.lambert_critical_derivatives` | The root of `criticalRoot` is unique. For $T=t(u)$ and fixed $\gamma=u/T$, the first three derivatives of $y_1$ exist on $t>1/\sqrt{\gamma}$. At $T$ they have values $0,0,d$ with $d<0$. |
| `LambertEuler.theorem2_regime2` | **Regime II ($\gamma_c < \gamma < 9$):** $y_1$ has exact critical points $T_{\mathrm{gel}} < t_{\min} < t_{\max} < 1$, strictly decreasing–increasing–decreasing (explaining AKOS Fig. 1 at $\gamma = 7.5$). |
| `LambertEuler.theorem2_regime3` | **Regime III ($\gamma \ge 9$):** $y_1$ has a unique critical point $t_{\max} \in (T_{\mathrm{gel}}, 1)$, strictly increasing–decreasing on $(T_{\mathrm{gel}}, \infty)$. |
| `LambertEuler.theorem2_complete_phase_diagram` | Summary bundle combining $y_1 y_2 < 1$, `y2_strictAntiOn`, right limits of the derivatives at gelation, `gammaCrit_bounds`, and all three regimes on $(1/\sqrt{\gamma}, \infty)$. |

## Scope of the Lean proofs

- [`Spectral.lean`](CoalescentLambert/Spectral.lean) proves the dichotomy by testing complex eigenvalues. [`Radius.lean`](CoalescentLambert/Radius.lean) identifies the eigenvalue tests with inequalities for Mathlib's spectral radius, including equality.
- [`Region.lean`](CoalescentLambert/Region.lean) proves the second assertion of Lemma 0. Rescaling the Picard recursion at any positive solution $z$ gives the recursion for $V\operatorname{diag}(z)$ at time one. Its limit is all ones exactly when the radius is at most one. The [proof details](PROOF.md#lean-proof-of-membership-and-uniqueness) explain both directions and the related branching process results of Jagers and Lagerås and of Gwynne and Liu.
- The corollary `LambertRegion.theorem1_supercritical` in the same module applies the comparison theorem at $0<t_1<t_2$ with $t_1\rho(M)>1$. Each $s_i$, each $\alpha_i s_i$ and the total $\sum_i\alpha_i s_i$ decrease strictly. Each $s_i$ tends to zero at infinity.
- [`Critical.lean`](CoalescentLambert/Critical.lean) differentiates the implicit equations on the open post-gelation interval. The theorem asserts the sign of the third derivative. Its proof computes the exact value.

## Local Verification

The 15 intentional specification holes in `Challenge.lean` correspond to the 15 exports in `Solution.lean`. In a Linux environment with Lean `v4.36.0`, the pinned dependencies and bubblewrap, run

```sh
lake build Challenge Solution CoalescentLambert.Sanity
lake comparator --config=comparator.json --paranoid
```

## Module Map

| File | Role |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) | Standalone specification and matching proofs |
| [`Defs.lean`](CoalescentLambert/Defs.lean) | Shared definitions of the maps and critical parameters |
| [`Proof.lean`](CoalescentLambert/Proof.lean) | Picard iteration, comparison theorem, bipartite branch and three regimes |
| [`Critical.lean`](CoalescentLambert/Critical.lean) | Regularity and critical derivatives |
| [`Resolvent.lean`](CoalescentLambert/Resolvent.lean) and [`Subcritical.lean`](CoalescentLambert/Subcritical.lean) | Positive comparison vector and the all-ones limit, including equality |
| [`Supercritical.lean`](CoalescentLambert/Supercritical.lean) | Supersolution from the modulus of a complex eigenvector and propagation of strictness |
| [`Spectral.lean`](CoalescentLambert/Spectral.lean) and [`Radius.lean`](CoalescentLambert/Radius.lean) | Threshold in terms of eigenvalues and Mathlib's spectral radius |
| [`Region.lean`](CoalescentLambert/Region.lean) | Rescaling the recursion, uniqueness in the closed spectral region and strict comparison above the threshold |
| [`RegionSanity.lean`](CoalescentLambert/RegionSanity.lean) | Scalar equality case and two positive solutions when the radius constraint is dropped |
| [`Sanity.lean`](CoalescentLambert/Sanity.lean), [`CriticalSanity.lean`](CoalescentLambert/CriticalSanity.lean) and [`SpectralSanity.lean`](CoalescentLambert/SpectralSanity.lean) | Known cases and counterexamples after dropping hypotheses |

## Provenance & Related Work

- **Prior literature & problem source:** Y. Kovchegov, P. T. Otto, and A. Yambartsev (*ALEA* 2021, `arXiv:1702.07764`) and Y. Kovchegov and P. T. Otto (*J. Stat. Phys.* 2023) developed multidimensional Lambert–Euler inversion for vector-multiplicative coalescence. H. Aravinda, Y. Kovchegov, P. T. Otto, and A. Sarkar (*Gelation in Vector Multiplicative Coalescence and Extinction in Multi-Type Poisson Branching Processes*, `arXiv:2409.06910v4`, Oct 2025) established equivalence with multi-type Poisson branching extinction probabilities and observed numerically in Section 3 (Figure 1, $\boldsymbol{\alpha} = (15, 2)$) that $y_1(t)$ can fail to decrease monotonically after gelation and conjectured a critical ratio.
- **AI disclosure:** Analysis, symbolic/50-digit checking, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini and OpenAI Codex. Comparator checks the proofs exported by [`Solution.lean`](Solution.lean) against the statements in [`Challenge.lean`](Challenge.lean).
