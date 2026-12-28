# Strongly Rayleigh Kernel-Root Product-Bernoulli Majorization (Alishahi–Barzegar Conjecture 4.15)

Level-wise and global majorization for finite strongly Rayleigh laws. Root localization is [Theorem 4.7](https://arxiv.org/pdf/2006.13923#page=20) of Alishahi and Barzegar.

[Alishahi and Barzegar, Theorem 4.7](https://arxiv.org/pdf/2006.13923#page=20) gives the root location. [Remark 4.14 and Conjecture 4.15](https://arxiv.org/pdf/2006.13923#page=25) distinguish the determinantal case from the general strongly Rayleigh question. The projection mixture and doubly stochastic matrix in the remark preserve cardinality. See also [Borcea and Brändén, Corollary 6.7](https://arxiv.org/pdf/math/0606360#page=28) for an earlier determinantal representation. The Lean result treats arbitrary finite strongly Rayleigh laws at each cardinality and derives the global comparison.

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
| `Alishahi2006SrMajorization.alishahi_2006_sr_levelwise_majorization` | **Level-wise theorem:** For every $k \in \mathbb{N}$, the restriction of the product-Bernoulli distribution $q_\lambda(A) = \prod_{i \in A} \lambda_i \prod_{i \notin A} (1 - \lambda_i)$ to $k$-element subsets $\{A \subseteq \mathrm{Fin}\,n : |A| = k\}$ majorizes the restriction of $p$ to $k$-element subsets ($q_\lambda^{(k)} \succ p^{(k)}$). |
| `Alishahi2006SrMajorization.alishahi_2006_sr_majorization` | **Alishahi–Barzegar Conjecture 4.15:** The full product-Bernoulli probability vector $q_\lambda$ majorizes $p$ on $2^{\mathrm{Fin}\,n}$ ($q_\lambda \succ p$). |

## Local Verification

The verification results in this section refer to the [earlier public snapshot](https://github.com/lskarada/math-proofs/tree/4a53e66212feefc057ff83d08800131592354c10/results/alishahi_2006_sr_majorization). Check the current files before relying on them.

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
- Alishahi and Barzegar prove root localization in §4.1, Theorem 4.7, and the entropy inequality in Theorem 4.10. Remark 4.14 treats determinantal processes by spectral projection mixing and double stochasticity.
- The three Lean declarations cover root localization, level-wise majorization and global majorization. The limiting argument in Lean uses subsequences and roots of characteristic polynomials.
- **AI disclosure:** Proof discovery, symbolic testing, and Lean 4 formalization were carried out by Lance Skarada with assistance from Google Antigravity / Gemini. Comparator checks the proofs exported by [`Solution.lean`](Solution.lean) against the statements in [`Challenge.lean`](Challenge.lean).
