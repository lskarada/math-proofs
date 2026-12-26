# Strongly Rayleigh Kernel-Root Product-Bernoulli Majorization (Alishahi–Barzegar Conjecture 4.15)

Pure-kernel Lean 4 (`v4.36.0`) formalization resolving Conjecture 4.15 of K. Alishahi and M. Barzegar (*Bernoulli* 28(2), 2022, `arXiv:2006.13923`, §4.3) for all Strongly Rayleigh distributions (including non-DPP Strongly Rayleigh laws) via a strictly stronger **level-wise majorization** theorem $q_\lambda^{(k)} \succ p_X^{(k)}$ on every cardinality level $k \in \{0, \dots, n\}$.

- **Statement specification (49 lines, zero local imports):** [`Challenge.lean`](Challenge.lean)
- **Full mathematical writeup & proof details:** [`PROOF.md`](PROOF.md)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (7 modules under [`Alishahi2006SrMajorization/`](Alishahi2006SrMajorization/))

## Formal ↔ Informal Statement Bridge (`Challenge.lean`)

In [`Challenge.lean`](Challenge.lean):
- `Alishahi2006SrMajorization.IsStronglyRayleigh p` formalizes a Strongly Rayleigh probability distribution $p : 2^{\mathrm{Fin}\,n} \to \mathbb{R}$ ($p_A \ge 0$, $\sum_A p_A = 1$, and generating polynomial $f_p(z) = \sum_A p_A \prod_{i \in A} z_i$ nonvanishing on $\mathcal{H}_+^n$).
- `Alishahi2006SrMajorization.diagKernelPoly p` formalizes the univariate diagonal kernel polynomial $\overline{g}_p(t) = \sum_{S \subseteq [n]} (-1)^{|S|} \mathbb{P}(S \subseteq X)\, t^{n - |S|} = \sum_A p_A (t - 1)^{|A|} t^{n - |A|}$.
- `Alishahi2006SrMajorization.Majorizes y x` formalizes Hardy–Littlewood–Pólya majorization $y \succ x$ on a finite type $\alpha$: equal total sums ($\sum_a x_a = \sum_a y_a$) and $\forall S \subseteq \alpha,\; \exists T \subseteq \alpha$ with $|T| = |S|$ and $\sum_{a \in S} x_a \le \sum_{a \in T} y_a$.

| Lean Declaration (`Challenge.lean`) | Informal Mathematical Statement |
| :--- | :--- |
| `Alishahi2006SrMajorization.alishahi_2006_sr_exists_roots` | For every Strongly Rayleigh distribution $p$ on $\mathrm{Fin}\,n$, `diagKernelPoly p` splits into $n$ real roots $\lambda_1, \dots, \lambda_n \in [0, 1]$: $\overline{g}_p(t) = \prod_{i=1}^n (t - \lambda_i)$. |
| `Alishahi2006SrMajorization.alishahi_2006_sr_levelwise_majorization` | **Stronger level-wise theorem:** For every $k \in \mathbb{N}$, the restriction of the product-Bernoulli distribution $q_\lambda(A) = \prod_{i \in A} \lambda_i \prod_{i \notin A} (1 - \lambda_i)$ to $k$-element subsets $\{A \subseteq \mathrm{Fin}\,n : |A| = k\}$ majorizes the restriction of $p$ to $k$-element subsets ($q_\lambda^{(k)} \succ p^{(k)}$). |
| `Alishahi2006SrMajorization.alishahi_2006_sr_majorization` | **Alishahi–Barzegar Conjecture 4.15:** The full product-Bernoulli probability vector $q_\lambda$ majorizes $p$ on $2^{\mathrm{Fin}\,n}$ ($q_\lambda \succ p$). |

## Local Verification

No `sorry`, `native_decide`, `bv_decide`, or custom axioms appear in `Solution.lean` or `Alishahi2006SrMajorization/*.lean` (`Challenge.lean` holds only the 3 intentional specification holes matched by `comparator.json`). All modules build on Lean `v4.36.0` with zero warnings, include polynomial-identity, positive-case ($n = 2$), and non-SR counterexample anti-tautology checks in [`Alishahi2006SrMajorization/Sanity.lean`](Alishahi2006SrMajorization/Sanity.lean), and passed `lake comparator --config=comparator.json --paranoid` across **5 distinct Lean 4 kernels in 6 Linux `bwrap` checks** (`Lean paranoid`, `lean4lean` [`50,511` decls], `nanoda`, `con-leche --verified` [`50,510` decls], `con-ron --verified` [`50,510` decls], `Lean default`; cold wall `3m 13s`, peak cgroup RAM `3.95 GB`, consumer check `PASS`, axioms strictly `[propext, Quot.sound, Classical.choice]`).

## Module Map

| File | Lines | Role |
| :--- | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 49 | Standalone statement surface (`3` definitions, `3` theorems, zero local imports) |
| [`Alishahi2006SrMajorization/Defs.lean`](Alishahi2006SrMajorization/Defs.lean) | 27 | Definitions of `IsStronglyRayleigh`, `diagKernelPoly`, and `Majorizes` |
| [`Alishahi2006SrMajorization/Stability.lean`](Alishahi2006SrMajorization/Stability.lean) | 1,332 | Möbius stability of $g_X$, root localization in $[0, 1]$, and conditioning closure for $X^{(0)}, X^{(1)}$ |
| [`Alishahi2006SrMajorization/Arrowhead.lean`](Alishahi2006SrMajorization/Arrowhead.lean) | 949 | Negative Herglotz poles/residues of $Q_1/M$ and symmetric arrowhead matrix $0 \preceq K \preceq I$ realization |
| [`Alishahi2006SrMajorization/Compound.lean`](Alishahi2006SrMajorization/Compound.lean) | 1,426 | Compound matrix $\det(I - K_\varepsilon) C_k(L_\varepsilon)$, Cauchy–Binet spectrum, Schur-complement blocks, and $\varepsilon \to 0^+$ limit |
| [`Alishahi2006SrMajorization/Majorization.lean`](Alishahi2006SrMajorization/Majorization.lean) | 471 | Direct sums, transitivity, Schur's eigenvalue-diagonal theorem, and block-diagonal pinching |
| [`Alishahi2006SrMajorization/Proof.lean`](Alishahi2006SrMajorization/Proof.lean) | 318 | Induction on $n$ proving level-wise and global majorization |
| [`Alishahi2006SrMajorization/Sanity.lean`](Alishahi2006SrMajorization/Sanity.lean) | 427 | Polynomial identity check, $n = 2$ positive case, and non-SR counterexample `target_not_trivial` |
| [`Solution.lean`](Solution.lean) | 31 | Thin public export matching `Challenge.lean` |

## Provenance & Related Work

- **Original open problem:** Kasra Alishahi and Milad Barzegar, *Paving property for real stable polynomials and strongly Rayleigh processes*, `arXiv:2006.13923`, *Bernoulli* 28(2), pp. 1198–1223 (May 2022), DOI `10.3150/21-BEJ1383`, Section 4.3, Conjecture 4.15.
- **Prior literature distinguished:** Alishahi and Barzegar (2022, §4.3) already established that the diagonal kernel polynomial $\overline{g}_p(t)$ splits with real roots in $[0, 1]$ (formalized here as `alishahi_2006_sr_exists_roots`), proved Conjecture 4.15 for determinantal point processes (DPPs) via Schur's theorem on compound matrices (Remark 4.14), and proved the resulting Shannon entropy inequality $H(X) \ge H(\operatorname{Bern}(\lambda))$ for all Strongly Rayleigh distributions (Theorem 4.10), building on the Strongly Rayleigh framework of J. Borcea, P. Brändén, and T. M. Liggett (*J. Amer. Math. Soc.* 22, 2009, `arXiv:0707.2340`).
- **Original contribution & scope:** While `alishahi_2006_sr_exists_roots` formalizes the $[0, 1]$ root splitting already proved in Alishahi and Barzegar (2022, §4.3), the new mathematical results are `alishahi_2006_sr_levelwise_majorization` (level-wise majorization $q_\lambda^{(k)} \succ p^{(k)}$ for every cardinality $k$) and `alishahi_2006_sr_majorization` (resolving Conjecture 4.15 for all Strongly Rayleigh distributions on finite ground sets, including non-DPP Strongly Rayleigh laws), formalized end-to-end in pure-kernel Lean 4 (`v4.36.0`).
- **AI disclosure:** Proof discovery, symbolic testing, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini; all three theorems are machine-checked directly from [`Challenge.lean`](Challenge.lean).
