# Full Resolution of Lyons's ICM 2014 Question on Determinantal Mixtures of Projection DPPs

**Author:** Lance Skarada

## Statement & Scope

In Section 2.5 (*Mixtures*, p. 8) of *Determinantal Probability: Basic Properties and Conjectures* (Proc. ICM 2014, Seoul, Vol. IV, pp. 137–161, `arXiv:1406.2707`), working on at most countable ground sets $E$ with an orthonormal basis $(v_k)_{k \ge 1}$ of $\ell^2(E)$, Russell Lyons poses two linked questions immediately after Theorem 2.11:

- **Part 1:** Can the random indicator sequence $\langle I_k ; k \ge 1 \rangle$ be taken to be a general determinantal probability measure $P^D$ (rather than independent Bernoullis) while keeping the mixture $\mu = \mathbb{E}[P^{H_I}]$ (where $H_I = \overline{\operatorname{span}}\{v_k : I_k = 1\}$) determinantal?
- **Part 2:** *"If such a mixture is not necessarily determinantal, must it be strongly Rayleigh or at least have negative correlations?"*

This writeup and Lean 4 (`v4.36.0`, Mathlib4) formalization resolve **both parts in full** across finite and countably infinite ground sets $E$ and orthonormal systems $(v_k)_{k \in \iota}$ in $\ell^2(E)$:

1. **Part 1 — Negative Answer (Finite `Fin 4` and Countably Infinite `ℕ`):**
   There exists an explicit rational orthogonal matrix $U_{\mathrm{ce}} \in O(4, \mathbb{Q})$ ($3 U_{\mathrm{ce}}$ integer) and rank-2 Hermitian positive contraction $0 \preceq D_{\mathrm{ce}} \preceq I_4$ ($3 D_{\mathrm{ce}}$ integer, eigenvalues $1, 1/3, 0, 0$) whose determinantal mixture $\mu = \mathbb{E}_{K \sim P^{D_{\mathrm{ce}}}}[P^{H_K}]$ on $E = \mathrm{Fin}\,4$ admits **no** determinantal kernel matrix $Q \in M_4(\mathbb{C})$ whatsoever (Hermitian or non-Hermitian). Padding $U_{\mathrm{ce}}$ by the identity on $k \ge 4$ and $D_{\mathrm{ce}}$ by $0$ on $k \ge 4$ lifts this counterexample verbatim to a complete orthonormal basis `b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)` and positive contraction $0 \preceq D \preceq I$ on $\ell^2(\mathbb{N})$ whose mixture admits no kernel $Q : \mathbb{N} \to \mathbb{N} \to \mathbb{C}$.
2. **Part 2 — Affirmative Answer (Finite and Countably Infinite `E, ι`, Generalized to Arbitrary Strongly Rayleigh Mixing Laws):**
   For any finite or countably infinite $E, \iota$, any orthonormal system $(v_k)_{k \in \iota}$ in $\ell^2(E)$ (covering any orthonormal basis of $\ell^2(E)$), and any determinantal probability measure $\nu = P^D$ ($0 \preceq D \preceq I$) on $2^\iota$—or more generally any probability measure $\nu$ on $2^\iota$ whose finite-window marginals are Strongly Rayleigh—the mixture probability measure $\mu = \mathbb{E}_{\omega \sim \nu}[P^{H_\omega}]$ on $2^E$ exists and satisfies:
   - **Strongly Rayleigh on every finite window:** for every finite $F \subseteq E$, the marginal $\mu|_F$ on $2^F$ is Strongly Rayleigh ($g_{\mu|_F}(z) \neq 0$ for all $z \in \mathbb{H}_+^F$).
   - **Brändén's Strong Rayleigh differential inequality:** for every finite $F \subseteq E$, distinct $i, j \in F$, and $x \in \mathbb{R}^F$, $g_{\mu|_F}(x) (\partial_i \partial_j g_{\mu|_F})(x) \le (\partial_i g_{\mu|_F})(x)(\partial_j g_{\mu|_F})(x)$.
   - **Negative correlations:** for all finite disjoint $A, B \subseteq E$, $\mu(\{\sigma : A \cup B \subseteq \sigma\}) \le \mu(\{\sigma : A \subseteq \sigma\}) \mu(\{\sigma : B \subseteq \sigma\})$.

To keep the `IsDetProb` and `IsDetProbMeas` hypotheses self-contained and non-vacuous locally, the specification also includes the classical Macchi–Soshnikov–Lyons existence helpers `exists_isDetProb` (finite $E$) and `exists_isDetProbMeas` (arbitrary $E$, via Kolmogorov extension).

## Proof Outline (Matching the Lean 4 Formalization)

### A. Finite Part 2 (`Determinant.lean`, `Contraction.lean`, `Rayleigh.lean`, `Proof.lean`)

1. **Existence helper and stability of $P^D$ (`Determinant.lean`):**
   - Column multilinearity (`det_col_mix_sum`) and block-triangular reduction (`det_mixCols_one`) yield $g_D(w) = \det(I_\iota - D + D W)$ and $\det(I_E - K + K Z) = \sum_{S \subseteq E} \det(\mathrm{mixCols}(K, I - K, S)) \prod_{e \in S} z_e$.
   - For $0 \preceq K \preceq I$, $\varepsilon$-regularization $K_\varepsilon = (1 - 2\varepsilon) K + \varepsilon I$ and Schur complementation (`Matrix.det_fromBlocks₁₁`) give positivity of every cylinder mass; letting $\varepsilon \to 0^+$ proves `exists_isDetProb`.
   - For $D \succeq 0$, a Hermitian square root $S^2 = D$ and Sylvester's identity (`Matrix.det_one_add_mul_comm`) give $\det(I - D + D W) = \det(I - D + S W S) \neq 0$ on $\mathbb{H}_+^\iota$.
2. **Projection DPP generating polynomial and stable symbol (`Determinant.lean`):**
   - Sylvester's identity with $U^* U = I_\iota$ yields $g_{H_K}(z) = \det((U^* Z U)_{K,K})$.
   - The bilinear symbol $G_U(y, z) = \det(Y + U^* Z U) = \sum_{J \subseteq \iota} (\prod_{k \notin J} y_k) \det((U^* Z U)_{J,J})$ is nonvanishing on $\mathbb{H}_+^\iota \times \mathbb{H}_+^E$.
3. **Elementary Contraction Lemma and inductive assembly (`Contraction.lean`, `Proof.lean`):**
   - If $A(\xi) + B(\xi) w + C(\xi) y + D(\xi) w y$ is nonvanishing on $\mathbb{H}_+^{m+2}$, then $B + C$ is either identically $0$ or nonvanishing on $\mathbb{H}_+^m$ (proved directly via affine complex lines, factorization $e(t) = t^k \tilde{e}(t)$, and the quadratic formula, without Hurwitz or Grace–Walsh–Szegő).
   - Starting from $F_0(w, y, z) = g_{p_I}(w) G_U(y, z)$ and contracting all $|\iota|$ pairs $(w_k, y_k)$ yields real stability of $g_\mu(z) = \sum_{K \subseteq \iota} p_I(K) g_{H_K}(z)$ (since $g_\mu(\mathbf{1}) = 1 \neq 0$).
4. **Brändén's inequality and negative correlations (`Rayleigh.lean`):**
   - Special cases of `contraction_lemma` show both differentiation $\partial_e$ and real specialization $z_e = r$ preserve real stability, yielding Brändén's differential inequality for all $i \neq j$, $x \in \mathbb{R}^E$ and division-free upward disjoint negative correlations $M(A \cup B) \le M(A) M(B)$.

### B. Part 1 Counterexample (`Part1Counterexample.lean` & `Countable.lean` §5)

5. **Explicit rational witness on `Fin 4` (`Part1Counterexample.lean`):**
   - Set
     $$U_{\mathrm{ce}} = \frac{1}{3} \begin{pmatrix} 1 & 2 & 2 & 0 \\ 2 & -1 & 0 & -2 \\ 2 & 0 & -1 & 2 \\ 0 & -2 & 2 & 1 \end{pmatrix}, \qquad D_{\mathrm{ce}} = \frac{1}{3} \begin{pmatrix} 1 & 0 & 1 & 0 \\ 0 & 1 & 1 & 0 \\ 1 & 1 & 2 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}.$$
   - Direct matrix arithmetic verifies $U_{\mathrm{ce}}^* U_{\mathrm{ce}} = I_4$, $D_{\mathrm{ce}} = \frac{1}{3} B B^* \succeq 0$, and $I_4 - D_{\mathrm{ce}} = \frac{1}{3} C C^* + E_3 E_3^* \succeq 0$.
   - The mixing law $P^{D_{\mathrm{ce}}}$ assigns weight $4/9$ to $\{2\}$, $1/9$ to each of $\{0\}, \{1\}, \{0,1\}, \{0,2\}, \{1,2\}$, and $0$ to all other subsets (supported strictly on $|K| \le 2$, so every $3 \times 3$ principal minor of $P_K$ vanishes).
   - Suppose any complex matrix $Q \in M_4(\mathbb{C})$ satisfies `IsDetProb Q μ`. Setting $R = 27 Q$, matching the 4 diagonal entries $(13, 5, 6, 12)$ and 6 off-diagonal products $R_{ij} R_{ji} \in \{20, 33, 84, 21, 24, 36\}$ together with the 4 vanishing $3 \times 3$ principal minors forces the four directed 3-cycles $U_0, U_1, U_2, U_3$ to satisfy $(U_0 - 84)^2 = -6804$, $(U_1 - 96)^2 = -31104$, $(U_2 - 216)^2 = -53136$, $(U_3 - 108)^2 = -6480$, giving real variables $z_0^2 = 21$, $z_1^2 = 6$, $z_2^2 = 41$, $z_3^2 = 5$.
   - Substituting into the cycle-product identity $U_0 U_1 U_2 U_3 = \prod_{i < j} (R_{ij} R_{ji}) = 1005903360$ and taking real parts after multiplying by $(14 - 3i z_0)$ forces $124 + 9 z_1 z_2 = -(4 z_2 + 18 z_1) z_3$. Squaring eliminates $z_3^2 = 5$ to give $59 + 4 z_1 z_2 = 0$, and squaring once more gives $3481 = 59^2 = 16 z_1^2 z_2^2 = 3936$, contradiction.
6. **Countably infinite `E = ℕ` lift (`Countable.lean` §5):**
   - Extending $U_{\mathrm{ce}}$ by $\delta_k$ for $k \ge 4$ yields an orthonormal basis `b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)` via `HilbertBasis.mk` and `Submodule.orthogonal_eq_bot_iff`.
   - Padding $D_{\mathrm{ce}}$ by $0$ for $k \ge 4$ satisfies $0 \preceq D|_J \preceq I$ for all finite $J \subseteq \mathbb{N}$ and forces $\nu(\{\omega : \exists k \ge 4, \omega(k) = \mathrm{true}\}) = 0$ by countable subadditivity (`measure_iUnion_null`).
   - Thus the `Finset.range 4` marginal of the countable mixture $\mu$ coincides with the `Fin 4` witness mixture via `integral_congr_ae`. Any `Q : ℕ → ℕ → ℂ` with `IsDetProbMeas Q μ` restricts to $Q_4 \in M_4(\mathbb{C})$ satisfying `IsDetProb Q_4 μ_ce`, contradicting step 5.

### C. Countable Part 2 (`Hurwitz.lean`, `Kolmogorov.lean`, `Countable.lean` §§1–4)

7. **Kolmogorov extension (`Kolmogorov.lean`):**
   - Builds `exists_projectiveLimit_of_marginals` via `MeasureTheory.projectiveLimit` for any consistent family of finite-window probability mass functions on `E → Bool`.
   - Derives `exists_isDetProbMeas` for arbitrary `[DecidableEq E]` and `0 ≤ K ≤ I` by combining `exists_isDetProb_impl` with `isDetProb_unique`.
8. **Finite-window isometric dilation (`Countable.lean` §2):**
   - For finite windows $F \subseteq E$ and $J \subseteq \iota$, the submatrix $V_{e,k} = v_k(e)$ satisfies $I_J - V^* V \succeq 0$ (since $\sum_{e \in F} |(\sum_k x_k v_k)(e)|^2 \le \|\sum_k x_k v_k\|_{\ell^2}^2 = \|x\|^2$).
   - Taking a Hermitian square root $W^2 = I_J - V^* V$ forms the isometry $\widetilde{U} = \binom{V}{W} : (F \oplus J) \times J$ ($\widetilde{U}^* \widetilde{U} = I_J$). Applying finite Part 2 (`lyons_1406_sr_mixture_strongly_rayleigh_impl`) to $\widetilde{U}$ and specializing all auxiliary coordinates `Sum.inr j` to $1$ (`genPolyStable_specCoeff`) shows that every truncated mixture $\mu_N|_F$ is Strongly Rayleigh.
9. **Uniform convergence & Bochner integration (`Countable.lean` §§1, 3):**
   - Expressing the orthogonal projection kernel onto $H_\omega = \overline{\operatorname{span}}\{v_k : \omega_k = \mathrm{true}\}$ via `HilbertBasis.hasSum_orthogonalProjectionOnto` gives `projKernel v ω e f = ∑' k, if ω k then v_k(e) * star (v_k(f)) else 0`.
   - Exhausting countable $\iota$ by monotone finite sets $J_N$, summability of $\|v_k(e) \overline{v_k(f)}\|$ gives uniform entrywise tail decay $\sup_\omega |K_{\mathrm{trunc},N}(\omega)_{e,f} - K_{\mathrm{full}}(\omega)_{e,f}| \le \mathrm{tail}_N(e, f) \to 0$ inside the compact closed unit polydisc $\{A \in \mathbb{C}^{F \times F} : |A_{e,f}| \le 1\}$.
   - Uniform continuity of `massOfMat S` on this compact polydisc gives uniform convergence $\sup_\omega |\mathrm{mass}_S(K_{\mathrm{trunc},N}(\omega)) - \mathrm{mass}_S(K_{\mathrm{full}}(\omega))| \to 0$, yielding measurability (`measurable_of_tendsto_metrizable`), integrability (`Integrable.of_bound`), and Bochner integral convergence $\mu_N|_F(S) \to \int_\omega (p_H(\omega)\,\mathrm{cyl}_{F,S})\,d\nu$.
10. **Algebraic Hurwitz closure and global assembly (`Hurwitz.lean`, `Countable.lean` §4):**
    - A purely algebraic bounded-degree 1D Hurwitz theorem (`univariate_hurwitz_bounded_deg`, using `IsAlgClosed.splits` and the elementary bound $|p_N(t)| \le 2^d |p_N(0)|$ on $|t| < \delta$) lifted along complex affine lines proves `isStronglyRayleigh_of_tendsto`: pointwise limits of Strongly Rayleigh measures on $2^F$ are Strongly Rayleigh.
    - Applying `exists_projectiveLimit_of_marginals` builds the global probability measure $\mu$ on `E → Bool`; Brändén's differential inequality and disjoint negative correlations follow on every finite $F$ and $F = A \cup B$.

## Provenance & Related Work

- **Problem source:** Russell Lyons, *Determinantal Probability: Basic Properties and Conjectures*, Proc. ICM 2014 (Seoul), Vol. IV, pp. 137–161, `arXiv:1406.2707`, §2.5 (p. 8).
- **Relation to Borcea–Brändén (2009) and Borcea–Brändén–Liggett (2009):** On finite $E, \iota$, once $G_U(y, z) = \det(Y + U^* Z U)$ is identified as the Borcea–Brändén algebraic symbol of the linear operator $T_U : p_I \mapsto \mu$, real stability of $T_U(g_{p_I})$ follows from Borcea–Brändén (`arXiv:0809.0401`, Invent. Math. 177 (2009), Theorem 1.2) together with determinantal stability of PSD pencils (Borcea–Brändén–Liggett, `arXiv:0707.2340`, JAMS 22 (2009), Proposition 3.2), and Brändén's inequality and negative correlations follow from Brändén (`arXiv:math/0605678`, Adv. Math. 216 (2007), Theorem 5.6) and Borcea–Brändén–Liggett (2009). Neither those papers nor subsequent inspected literature (2009–2026) resolved Part 1 (counterexample to determinantality for $P^D$-weighted orthonormal projections) or Part 2 (Strong Rayleighness and negative correlations of $\mathbb{E}_{I \sim \nu}[P^{H_I}]$ on finite or countable $E, \iota$).
- **Classical existence helpers (`exists_isDetProb`, `exists_isDetProbMeas`) & prior Lean 4 work:** Existence of determinantal probability measures for $0 \preceq K \preceq I$ is classical (Macchi, Adv. Appl. Probab. 7 (1975), 83–122, `doi:10.2307/1425855`; Soshnikov, Russian Math. Surveys 55 (2000), 923–975, `arXiv:math/0002099`; Lyons, Publ. Math. IHÉS 98 (2003), 167–212, `arXiv:math/0204325`, §8). Prior Lean 4 work in `openai/math` Result Family 231 (`StronglyRayleighDPP.lean`, released 2026-10-06) formalizes countable single-DPP existence/uniqueness (`countable_positive_contraction_dpp_exists_unique`) and finite single-DPP Strong Rayleighness (`finite_positive_contraction_dpp_is_strongly_rayleigh`), which overlaps our local supporting helpers `exists_isDetProb` and `exists_isDetProbMeas` but does not address projection-DPP mixtures or Lyons §2.5.
- **Verification note:** Zero `sorry`, `admit`, `native_decide`, `bv_decide`, `polyrith`, or custom axioms appear in `Solution.lean` or `Lyons1406DppMixture/*.lean` (`Challenge.lean` contains only the eight intentional specification holes matched by `comparator.json`). All eight theorems depend strictly on `propext`, `Classical.choice`, and `Quot.sound`.
