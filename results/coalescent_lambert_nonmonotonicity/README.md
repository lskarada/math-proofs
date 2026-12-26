# Exact Post-Gelation Monotonicity Phase Diagram for Multidimensional Lambert–Euler Inversion

Pure-kernel Lean 4 (`v4.36.0`) formalization resolving the Section 3 post-gelation monotonicity remark of H. Aravinda, Y. Kovchegov, P. T. Otto, and A. Sarkar (`arXiv:2409.06910v4`, Oct 2025) and establishing universal strict monotonicity of multi-type branching extinction probabilities and non-gel masses for general nonnegative irreducible interaction matrices.

- **Statement specification (223 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (3 modules under [`CoalescentLambert/`](CoalescentLambert/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

### Definitions (`LambertEuler.*`)
- **General multi-type branching model:** `IsNonnegMatrix`, `IsIrreducibleNonzero`, `weightedMatrix` ($M = V \operatorname{diag}(\alpha)$), `bpMap` ($\varphi_i(t, s) = \exp(-t \sum_j M_{ij}(1 - s_j))$), `picardIter` ($x^{(0)} = 0$, $x^{(n+1)} = \varphi(t, x^{(n)})$), and `minimalFixedPoint` (the coordinatewise limit of `picardIter M t`).
- **Bipartite Lambert–Euler system:** `bipartiteV` ($\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$), `bipartiteAlpha` ($(\gamma, 1)$), `tGel` ($T_{\mathrm{gel}}(\gamma) = 1/\sqrt{\gamma}$), `psi` ($\psi_t(y) = t e^{\gamma t (e^{y - t} - 1)}$), `gFun` ($g_t(y) = \psi_t(y) - y$), `y2` (unique root in $(0, t)$ for $t > T_{\mathrm{gel}}$), `y1` ($\gamma t e^{y_2(t) - t}$), and analytic derivatives `y1Deriv`, `y2Deriv`.
- **Exact one-variable phase boundary:** `tParam` ($t(u) = \frac{u^2 - 3u + 1}{u(u - 2)}$), `gammaParam` ($\gamma(u) = \frac{u^2(u - 2)}{u^2 - 3u + 1}$), `HParam` ($\mathcal{H}(u) = u(1 - e^{-(u - 3)/(u - 2)}) - \ln(u^2 - 3u + 1)$), `uCrit` (unique root $u_c \in (4, 5)$ of `HParam`), `gammaCrit` ($\gamma_c = \gamma(u_c)$), and `tCrit` ($t_c = t(u_c)$).

### Main Theorems (`Challenge.lean`)

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `LambertEuler.theorem1_irreducible` | **Theorem 1 (General nonnegative irreducible $V$):** Given $0 < t_1 < t_2$ and a supercritical fixed point $s_1 \in (0, 1)^k$ of `bpMap (weightedMatrix V α) t₁`, `minimalFixedPoint` strictly decreases coordinatewise, every component non-gel mass $\alpha_i s_i(t)$ and total non-gel mass $\sum_i \alpha_i s_i(t)$ strictly decrease, and $s_i(t) \to 0$ as $t \to \infty$. |
| `LambertEuler.bipartite_LE_unique` | For $\gamma > 0$ and $t > T_{\mathrm{gel}}(\gamma)$, $(y_1(\gamma, t), y_2(\gamma, t))$ is the unique solution of the bipartite Lambert–Euler system in $(0, \gamma t) \times (0, t)$. |
| `LambertEuler.bipartite_y_is_minimalFixedPoint` | Connects Theorem 2 to Theorem 1: $(y_1(\gamma, t)/(\gamma t), y_2(\gamma, t)/t)$ equals `minimalFixedPoint` for `bipartiteV`, `bipartiteAlpha γ`. |
| `LambertEuler.y2_strictAntiOn` | For every $\gamma \ge 1$, $y_2(\gamma, t)$ is strictly decreasing on $(T_{\mathrm{gel}}(\gamma), \infty)$. |
| `LambertEuler.tendsto_y1Deriv_y2Deriv_tGel` | Exact gelation right-derivatives: $y_1'(\gamma, t) \to \frac{\gamma(\sqrt{\gamma} - 3)}{\sqrt{\gamma} + 1}$ and $y_2'(\gamma, t) \to -\frac{3\sqrt{\gamma} - 1}{\sqrt{\gamma} + 1}$ as $t \downarrow T_{\mathrm{gel}}(\gamma)$. |
| `LambertEuler.uCrit_spec` | $u_c \in (4, 5)$ is the unique zero of $\mathcal{H}(u)$ on $[4, \infty)$. |
| `LambertEuler.gammaCrit_bounds` | Rigorous rational enclosure $32/5 < \gamma_c < 75/11 < 9$ (numerically $\gamma_c = 6.6356205479\dots$). |
| `LambertEuler.theorem2_regime1_strict_lt` | **Regime I ($1 \le \gamma < \gamma_c$):** $y_1'(\gamma, t) < 0$ everywhere and $y_1$ is strictly decreasing on $(T_{\mathrm{gel}}, \infty)$. |
| `LambertEuler.theorem2_regime1_critical` | **Critical boundary ($\gamma = \gamma_c$):** $y_1'(\gamma_c, t_c) = 0$, $y_1'(\gamma_c, t) < 0$ for $t \neq t_c$, and $y_1$ is strictly decreasing on $(T_{\mathrm{gel}}, \infty)$. |
| `LambertEuler.theorem2_regime2` | **Regime II ($\gamma_c < \gamma < 9$):** $y_1$ has exact critical points $T_{\mathrm{gel}} < t_{\min} < t_{\max} < 1$, strictly decreasing–increasing–decreasing (explaining AKOS Fig. 1 at $\gamma = 7.5$). |
| `LambertEuler.theorem2_regime3` | **Regime III ($\gamma \ge 9$):** $y_1$ has a unique critical point $t_{\max} \in (T_{\mathrm{gel}}, 1)$, strictly increasing–decreasing on $(T_{\mathrm{gel}}, \infty)$. |
| `LambertEuler.theorem2_complete_phase_diagram` | Summary bundle combining $y_1 y_2 < 1$, `y2_strictAntiOn`, gelation right-derivatives, `gammaCrit_bounds`, and all three regimes on $(1/\sqrt{\gamma}, \infty)$. |

## Local Verification

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `CoalescentLambert/*.lean` (`Challenge.lean` holds only the 12 intentional specification holes matched by `comparator.json`). All modules build on Lean `v4.36.0` with zero warnings, include 10 concrete sanity, known-case ($\gamma = 1, 32/5, 15/2, 9, 10$), and anti-tautology checks in [`CoalescentLambert/Sanity.lean`](CoalescentLambert/Sanity.lean), and passed `lake comparator --config=comparator.json --paranoid` across **5 distinct Lean 4 kernels in 6 Linux `bwrap` checks** (`Lean paranoid`, `lean4lean` [`26,764` decls], `nanoda`, `con-leche --verified` [`26,763` decls], `con-ron --verified` [`26,763` decls], `Lean default`; cold wall `1m 48s`, peak cgroup RAM `2.67 GB`, consumer check `PASS`, axioms strictly `[propext, Quot.sound, Classical.choice]`).

### Exact Scope Notes
- `theorem1_irreducible` takes a supercritical fixed point $s_1 \in (0, 1)^k$ at $t_1$ as input rather than invoking Perron–Frobenius $\rho(M)$ (proved analytically in `PROOF.md` Lemma 0; constructed directly in Lean for the bipartite case by `bipartite_y_is_minimalFixedPoint`).
- `theorem2_regime1_critical` proves $y_1'(\gamma_c, t_c) = 0$, $y_1'(\gamma_c, t) < 0$ for $t \neq t_c$, and `StrictAntiOn`; the higher-derivative check $y_1''(t_c) = 0 > y_1'''(t_c)$ is proved analytically in `PROOF.md`.

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 223 | Standalone statement surface (`21` definitions, `12` theorems, zero local imports) |
| [`CoalescentLambert/Defs.lean`](CoalescentLambert/Defs.lean) | 112 | Statement definitions matching `Challenge.lean` verbatim |
| [`CoalescentLambert/Proof.lean`](CoalescentLambert/Proof.lean) | 2,738 | Complete proofs of Theorems 1 and 2 (`namespace LambertEulerProof`) |
| [`CoalescentLambert/Sanity.lean`](CoalescentLambert/Sanity.lean) | 257 | Known-case checks ($\gamma = 1, 32/5, 15/2, 9, 10$) and anti-tautologies |
| [`Solution.lean`](Solution.lean) | 123 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Prior literature & problem source:** Y. Kovchegov, P. T. Otto, and A. Yambartsev (*ALEA* 2021, `arXiv:1702.07764`) and Y. Kovchegov and P. T. Otto (*J. Stat. Phys.* 2023) developed multidimensional Lambert–Euler inversion for vector-multiplicative coalescence. H. Aravinda, Y. Kovchegov, P. T. Otto, and A. Sarkar (*Gelation in Vector Multiplicative Coalescence and Extinction in Multi-Type Poisson Branching Processes*, `arXiv:2409.06910v4`, Oct 2025) established equivalence with multi-type Poisson branching extinction probabilities and observed numerically in Section 3 (Figure 1, $\boldsymbol{\alpha} = (15, 2)$) that $y_1(t)$ can fail to decrease monotonically after gelation, leaving the monotonicity characterization open.
- **Original contribution & scope:** Proves universal post-gelation monotonicity of extinction probabilities and non-gel masses for general nonnegative irreducible nonzero $V$ (Theorem 1) and resolves the complete three-regime bipartite phase diagram with exact boundaries $\gamma_c = \gamma(u_c) \in (32/5, 75/11)$ and $\gamma = 9$ (Theorem 2), formalized in pure-kernel Lean 4 (`v4.36.0`).
- **AI disclosure:** Analysis, symbolic/50-digit checking, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini; all 12 theorems are machine-checked directly from [`Challenge.lean`](Challenge.lean).
