# Mathematical Proof: Sharp `2/15` Purity Threshold for Three-Qubit Stabilizer States

The Lean results concern exactly three qubits. [Mahmud, 3 December 2026](https://github.com/jpbruneton/open_quantum_problems/issues/74) reports a general bound and sharpness for all qubit counts. The formula $1/(d-1/2)$ at $d=8$ gives $2/15$. The E29 report on Mahmud’s submission describes partial Lean support and a different proof via Pauli compression. [The E29 catalogue](https://openquantumproblems.com/p/E29) discusses the general result. [Issue 70](https://github.com/jpbruneton/open_quantum_problems/issues/70) was withdrawn. Here the upper bound uses a degree-eight Clifford-symmetric certificate. [MoistGavin’s Lean source](https://gist.github.com/MoistGavin/ecaf2ed74af7a8d21375385da448205b) of 12 December 2026 also states containment through $2/15$. Its theorem `OMA.S_three_qubit_magic_purity_threshold.main` uses weights on valid generating triples. It does not state the sharpness conclusion. The comparison concerns the posted declaration and does not attest to a rebuild of that code.

[Yujie Zhang’s three-qubit proof](https://open-context.jan-bulling.com/contribution/5.10) of 19 November 2026 uses polynomial witness certificates, interpolation and a contact state for sharpness. [Yixuan Wang’s OpenContexts contribution 5.18](https://open-context.jan-bulling.com/contribution/5.18) formalizes [Rafael Wagner’s argument](https://open-context.jan-bulling.com/contribution/5.14). The [Lean development](https://github.com/Chaossssssssss/lean_magic_witness/blob/1c302e2e41b8a54ffc2d98ecd80dd164654a10d8/src/Main.lean#L21-L43) states both results for every positive qubit count. `OpenContext514.stabilizer_inball` assumes a Hermitian trace-one matrix and includes equality. `OpenContext514.stabilizer_inball_optimal` gives a positive semidefinite exterior state with purity strictly below any larger bound. Taking three qubits and $R=2/15+\varepsilon$ gives the stated endpoints under the corresponding stabilizer and basis conventions. Wang uses a Clifford orbit and this package uses commuting Pauli generators. We compared the declarations without rebuilding that project or formalizing a translation between the two representations.

[Zhang and Wagner](https://github.com/yujie4phy/stabilizer-inradius/blob/da02c9ce3e03784517149d9377bc06f1ccec8cd1/README.md#the-opencontexts-collaboration) credit their OpenContexts contributions 5.13 and 5.14 of 19 November 2026. The inductive argument uses Aronszajn’s inequality. Their [moment argument](https://github.com/yujie4phy/stabilizer-inradius/blob/da02c9ce3e03784517149d9377bc06f1ccec8cd1/StabilizerInradius/Theorem2.lean#L27-L40) establishes a maximum witness purity of two in `StabilizerInradius.maximum_witness_purity` and the reciprocal parameter $1/2$ in `StabilizerInradius.theorem2_qubit_inradius`. The geometric threshold is a consequence of that dual result. The contribution here is an explicit degree-eight certificate for three qubits.

[Mahmud and Saikot, Corollary 2](https://zenodo.org/records/25581341) give the general containment and sharpness claim in their December revision. They acknowledge concurrent work by Jinfu Gu. Gu’s [issue 70](https://github.com/jpbruneton/open_quantum_problems/issues/70) is marked withdrawn.

Two other public Lean sources overlap this result. [PR 283011](https://github.com/lefttosolve2/open-math-agents/pull/283011) reports containment via a degree-six Clifford-invariant sum-of-squares argument. The certificate here uses degree eight. [PR 245595](https://github.com/lefttosolve2/open-math-agents/pull/245595) includes `Checks.F4_sharp`, which puts the exterior state's purity strictly between $2/15$ and $2/15+\varepsilon$. That implies the weak upper endpoint used here. The author reports a separate containment proof. The main declaration in the cited file still has a proof hole. These comparisons do not certify the other projects’ builds.

Iris Ye supplied the [Prove2Me statement](https://prove2.me/theorems/dfdfbf9d-ba1d-5d79-8fa1-7b9ee2bb8c6a) of `TriangleMagic.theorem_5`. The separate [solution by @wurtle](https://github.com/prove2me/formalpedia/blob/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a/Solutions/hex_df/hex_df/Sol_TriangleMagic_theorem_5.lean#L870) is marked [accepted](https://prove2.me/submissions/d53b5899-3cf6-401b-a3be-ca60e6958447) and dated 18 December 2026. For every positive qubit count it gives an exterior density matrix within any positive tolerance of the threshold. At three qubits this yields the sharpness bound used here under the respective stabilizer conventions. We inspected the published source without rebuilding that project.

**Author:** Lance Skarada  
**Formalization:** Pure-kernel Lean 4 (`v4.36.0`), [`Challenge.lean`](Challenge.lean) (64 lines) & [`Solution.lean`](Solution.lean)

---

## 1. Theorem Statement & Provenance

Let $\mathcal{P}_3 = \{I, X, Y, Z\}^{\otimes 3}$ be the 64 three-qubit Pauli operators on $\mathbb{C}^8$, and let $\mathrm{StabilizerStates}_3 \subset M_8(\mathbb{C})$ be the set of pure three-qubit stabilizer states
$$|\psi\rangle\langle\psi| = \frac{1}{8}(I + g_1)(I + g_2)(I + g_3), \qquad \operatorname{Tr}(|\psi\rangle\langle\psi|) = 1,$$
where $g_1, g_2, g_3 \in \{\pm P : P \in \mathcal{P}_3\}$ pairwise commute. There are exactly `1,080` such pure states, grouped into `135` Lagrangian subspaces of $\mathbb{F}_2^6$ with `8` orthogonal states per subspace. Let $\mathrm{STAB}_3 := \operatorname{conv}_{\mathbb{R}}(\mathrm{StabilizerStates}_3)$ be the three-qubit stabilizer polytope.

**Theorem 1 (`Stab3Purity.stab3_purity_threshold`).** *Every three-qubit density matrix $\rho \in M_8(\mathbb{C})$ ($\rho \succeq 0$, $\operatorname{Tr}(\rho) = 1$) satisfying*
$$\operatorname{Tr}(\rho^2) \le \frac{2}{15}$$
*lies in $\mathrm{STAB}_3$.*

**Theorem 2 (`Stab3Purity.stab3_purity_threshold_sharp`).** *The constant $\frac{2}{15}$ is sharp: for every $\varepsilon > 0$, there exists a three-qubit density matrix $\rho \in M_8(\mathbb{C})$ with $\operatorname{Tr}(\rho^2) \le \frac{2}{15} + \varepsilon$ and $\rho \notin \mathrm{STAB}_3$.*

[Liu, Haug, Ye, Liu and Roth, Theorem 5 and Appendix C](https://arxiv.org/pdf/2512.16777v2#page=4) already give the exterior states required for sharpness. Conjecture 1 there asks for the matching containment bound. This package checks the three-qubit specialization and an explicit sharpness construction.

---

## 2. Reduction to the 62-Sphere via Hahn–Banach Separation

Write any Hermitian trace-1 matrix $\rho \in M_8(\mathbb{C})$ in the Pauli Bloch basis:
$$\rho = \frac{1}{8}\left(I_8 + \sum_{a=1}^{63} r_a P_a\right), \qquad r_a = \operatorname{Tr}(\rho P_a) \in \mathbb{R}.$$
Since $\operatorname{Tr}(P_a P_b) = 8 \delta_{ab}$, the purity of $\rho$ is
$$\operatorname{Tr}(\rho^2) = \frac{1 + \|r\|_2^2}{8}.$$
Hence $\operatorname{Tr}(\rho^2) \le \frac{2}{15}$ is equivalent to $\|r\|_2^2 \le \frac{1}{15}$.

Each pure stabilizer state $s_k \in \mathrm{StabilizerStates}_3$ ($k \in \{0, \dots, 1079\}$) has Bloch vector $v_k \in \{-1, 0, +1\}^{63}$ supported on its `7` nontrivial commuting stabilizer elements, so $\|v_k\|_2^2 = 7$. The map $r \mapsto \frac{1}{8}(I_8 + \sum_{a=1}^{63} r_a P_a)$ is an affine isomorphism sending $\operatorname{conv}(\{v_k\}_{k=0}^{1079})$ onto $\mathrm{STAB}_3$.

Suppose for contradiction that $\|r\|_2^2 \le \frac{1}{15}$ yet $r \notin \operatorname{conv}(\{v_k\})$. By the finite-dimensional Hahn–Banach separation theorem (`exists_sphere_separator_of_not_mem_convexHull` in `Stab3Purity/PauliBloch.lean`), there exists a vector $x \in \mathbb{R}^{63}$ normalized to the sphere of squared radius `15`,
$$\sum_{a=1}^{63} x_a^2 = 15,$$
such that
$$u_k(x) := \sum_{a=1}^{63} x_a (v_k)_a < 1 \qquad \text{for every } k \in \{0, \dots, 1079\}.$$
(Indeed, separating $r$ strictly from the compact convex set $K = \operatorname{conv}(\{v_k\})$ gives $\langle w, v_k \rangle < \langle w, r \rangle \le \|w\|_2 \|r\|_2 \le \|w\|_2 / \sqrt{15}$; rescaling $x := \frac{\sqrt{15}}{\|w\|_2} w$ yields $\|x\|_2^2 = 15$ and $\langle x, v_k \rangle < 1$.)

---

## 3. Degree-8 Polynomial Witness on the 135 Stabilizer Bases

Define the univariate degree-8 polynomial
$$P_8(u) := (1 - u)(u + 7)(u + 1)^2(u + 3)^4.$$
Expanding $-P_8(u)$ gives exact integer coefficients:
$$-P_8(u) = u^8 + 20 u^7 + 156 u^6 + 604 u^5 + 1166 u^4 + 780 u^3 - 756 u^2 - 1404 u - 567.$$

**Lemma 3.1 (`sum_P8_pos_of_lt_one` in `Stab3Purity/PauliBloch.lean`).** *For any $x \in \mathbb{R}^{63}$ with $\|x\|_2^2 = 15$ and $\max_{k} u_k(x) < 1$, we have*
$$\sum_{k=0}^{1079} P_8(u_k(x)) > 0.$$

*Proof.* Partition $\{0, \dots, 1079\}$ into the `135` stabilizer bases $B_L$ ($|B_L| = 8$). Within each basis $B_L$, the 8 stabilizer states sum to $I_8$, so $\sum_{k \in B_L} v_k = 0$ and therefore $\sum_{k \in B_L} u_k = 0$. Across all `1,080` states, every nontrivial Pauli $P_a$ belongs to exactly `15` Lagrangian subspaces (`15 × 8 = 120` states with sign $\pm 1$), giving
$$\sum_{k=0}^{1079} u_k = 0, \qquad \sum_{k=0}^{1079} u_k^2 = 120 \sum_{a=1}^{63} x_a^2 = 1{,}800.$$
Notice that for every $u < 1$:
- If $u > -7$, then $(1 - u) > 0$, $(u + 7) > 0$, $(u + 1)^2 \ge 0$, and $(u + 3)^4 \ge 0$, so $P_8(u) \ge 0$ (with strict inequality unless $u \in \{-1, -3\}$).
- Could $u_k \le -7$ for some $k$? Since $k$ lies in a basis $B_L$ of size `8` with $\sum_{j \in B_L} u_j = 0$ and $u_j < 1$ for all $j \in B_L \setminus \{k\}$, we have
  $$u_k = -\sum_{j \in B_L \setminus \{k\}} u_j > -7.$$
Thus $u_k \in (-7, 1)$ for **every** $k \in \{0, \dots, 1079\}$, making every summand $P_8(u_k) \ge 0$. Finally, could $u_k \in \{-1, -3\}$ for all `1,080` indices? No, because that would force $\sum_k u_k \le -1{,}080 < 0$, contradicting $\sum_k u_k = 0$. Therefore at least one term is strictly positive, so $\sum_{k=0}^{1079} P_8(u_k) > 0$. $\square$

---

## 4. Three-Qubit Clifford Symmetrization and 251 Canonical Orbits

Let $C_3$ be the finite subgroup of signed permutations generated by the twelve Clifford actions in [CliffordGenerators.lean](Stab3Purity/CliffordGenerators.lean). The proof uses their transitive action on the 1,080 stabilizer vectors. It requires only the positivity of the group order. For any function $f$ on $\mathbb R^{63}$, the averaging operator is
$$\operatorname{Av}_{C_3}[f](x) := \frac{1}{|C_3|} \sum_{g \in C_3} f(g \cdot x).$$
By transitivity of $C_3$ on the `1,080` stabilizer states (`avg_P8_eq_AvC3`),
$$\frac{1}{1080}\sum_{k=0}^{1079} P_8(\langle x, v_k \rangle) = \operatorname{Av}_{C_3}\big[P_8(\langle \cdot, v_0 \rangle)\big](x),$$
where $v_0$ is the Bloch vector of $|000\rangle\langle 000|$ (supported on the 7 diagonal $Z$-type Paulis).

The certificate uses 251 representative monomials of degree at most eight. In [CliffordOrbits.lean](Stab3Purity/CliffordOrbits.lean), `canonRep` stores the representatives. The identity `negAvP8_eq_sum_orbits` expands $-\operatorname{Av}_{C_3}[P_8(\langle \cdot,v_0\rangle)]$ in their averages. This identity does not require a classification of all invariant polynomials.

---

## 5. Wedderburn Block Sum-of-Squares Certificate

To obtain a contradiction with Lemma 3.1, it suffices to prove
$$\operatorname{Av}_{C_3}\big[P_8(\langle \cdot, v_0 \rangle)\big](x) \le 0 \qquad \text{whenever } \sum_{a=1}^{63} x_a^2 = 15.$$
Equivalently, we exhibit two exact rational positive semidefinite matrices $Q_0, Q_1$ and `37` rational sphere-ideal multipliers $h_0, \dots, h_{36}$ (associated with `37` canonical degree-$\le 6$ orbits $\eta_j$) such that, as an **exact polynomial identity in $\mathbb{Q}[x_1, \dots, x_{63}]$**,
$$-\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)](x) = \operatorname{Av}_{C_3}\!\left[m_0^\top Q_0 m_0\right]\!(x) + 63\,\operatorname{Av}_{C_3}\!\left[m_1^\top Q_1 m_1\right]\!(x) + \left(\sum_{a=1}^{63} x_a^2 - 15\right)\sum_{j=0}^{36} h_j\,\operatorname{Av}_{C_3}[\eta_j](x).$$

The two SOS blocks correspond to the two relevant isotypic / induced blocks of $C_3$ acting on degree-$\le 4$ monomials:

| Block | Symmetry Group $G$ | Multiplicity | Basis Size $N$ | Monomial Orbits $K$ | Raw Pair Orbits $M_{\text{raw}}$ | Sym. Basis $M_{\text{sym}}$ | Covering Vertices | Margin $\varepsilon$ | $\|\Delta\|_F / \varepsilon$ (`verify_exact.py`) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`B0`** | $C_3$ (12 gens) | `1` | `3,340` | `7` | `252` | `147` | `49` (`2` shards) | `73 / 1024` | `0.463229 < 1` |
| **`B1`** | $\operatorname{Stab}_{C_3}(Z_1)$ (9 gens) | `63` | `2,300` | `16` | `1,267` | `701` | `176` (`4` shards) | `5 / 1024` | `0.995876 < 1` |

- **Sphere-ideal multipliers `H`:** `37` degree-$\le 6$ orbits (`32` nonzero rational coefficients).
- **Exact 251-orbit integer verification (`Stab3Purity/Proof.lean`):** Clearing denominators (`lcm` of $D_{Q_0}$, $D_{Q_1}$, $D_H$) yields a `36`-digit common denominator
  $$D_{\text{tot}} = 123\,826\,996\,834\,849\,952\,677\,325\,501\,890\,560\,000$$
  for which all `251` linear orbit equations hold with **exact integer equality** (`checkOrbitEq_0` through `checkOrbitEq_15`, `0` mismatches).

### 5.1 Exact Zero-Float PSD Certification (Jordan-Projector + Frobenius-Norm Lemma)

Because $Q_0$ and $Q_1$ have nontrivial nullspaces (enforced by algebraic dependencies among monomials on the sphere), we cannot use strict Cholesky directly without projecting onto the support subspace. Instead, for each block $B \in \{B_0, B_1\}$, we store four $G$-equivariant symmetric matrices $P, R, Q, \Delta \in \mathbb{Q}^{N \times N}$ expanded in the symmetric commutant basis $\{E_s\}_{s=0}^{M_{\text{sym}}-1}$ and prove the following four exact properties (`quadForm_nonneg_of_sqrt_frob` in `Stab3Purity/KroneckerCommutant.lean`):

1. **Orthogonal Projector:** $P^\top = P$ and $P^2 = P$.
2. **Range Containment via 3-Line Jordan Lemma:** $P\Delta + \Delta P = 2\Delta$ together with $P^2 = P$ implies $P\Delta = \Delta$ (multiply on the left and right by $P$ to obtain $P\Delta P = P\Delta$ and $P\Delta P = \Delta P$, hence $P\Delta = \Delta P = \Delta$).
3. **Exact Decomposition:** $Q = R^2 + \varepsilon P + \Delta$ with $R^\top = R$, $\Delta^\top = \Delta$, and $\varepsilon > 0$.
4. **Frobenius Spectral Bound:** $\|\Delta\|_F^2 = \sum_{s=0}^{M_{\text{sym}}-1} \mathrm{nnz}(E_s)\,\Delta_s^2 \le \varepsilon^2$ (certified directly in exact integer arithmetic in `B0Kron.lean` and `B1Kron.lean`; the decimal ratios `0.463229` and `0.995876` above are auxiliary witness readouts from `verify_exact.py`).

From (1)–(4), for every $v \in \mathbb{R}^N$:
$$v^\top Q v = \|R v\|_2^2 + \varepsilon \|P v\|_2^2 + (P v)^\top \Delta (P v) \ge \varepsilon \|P v\|_2^2 - \|\Delta\|_F \|P v\|_2^2 = (\varepsilon - \|\Delta\|_F)\|P v\|_2^2 \ge 0,$$
where $(P v)^\top \Delta (P v) = v^\top P \Delta P v = v^\top \Delta v$ uses $P\Delta = \Delta = \Delta P$ and Cauchy–Schwarz bounds $|w^\top \Delta w| \le \|\Delta\|_F \|w\|_2^2$.

### 5.2 Equivariant Covering Reduction & Pure-Kernel Kronecker Checking

The matrices $P,R,Q,\Delta$ are symmetric and $G$-equivariant. So are $P^2$, $R^2$ and $P\Delta+\Delta P$, since transposition reverses the two factors and hence exchanges the mixed terms. Two symmetric equivariant matrices agree globally on all $N^2$ entries if and only if they agree on **one representative entry $(r_s, v_s)$ per symmetric pair orbit** $s \in \{0, \dots, M_{\text{sym}}-1\}$ (`eq_of_agree_on_cover`). Greedily sharing column vertices compresses all `147` entries of `B0` onto `49` covering vertices (`2` shards) and all `701` entries of `B1` onto `176` covering vertices (`4` shards). Each dot product $\sum_{j=0}^{N-1} A_{r,j} B_{v,j}$ is verified in exact integer arithmetic inside the Lean kernel without `native_decide` by bit-packing 128-term chunks via Kronecker shifting (`KronShift.lean`).

Combining `B0.AvC3_Q_nonneg`, `B1.AvC3_Q_nonneg`, and the exact 251-orbit identity gives $\operatorname{Av}_{C_3}[P_8(\langle \cdot, v_0 \rangle)](x) \le 0$ whenever $\|x\|_2^2 = 15$, contradicting Lemma 3.1 and completing the proof of Theorem 1. $\square$

---

## 6. Proof of Sharpness (Theorem 2)

Define the 15-term witness operator $W = \sum_{a=1}^{63} x^*_a P_a$ with $x^* \in \{-1, 0, +1\}^{63}$ given explicitly by:
$$\begin{aligned}
W &= I \otimes I \otimes (-X + Y + Z) \\
  &\quad + (Y \otimes Z + Z \otimes Y - X \otimes X) \otimes (I + X - Y - Z).
\end{aligned}$$
Explicitly, the 15 nonzero Pauli terms are:
$$-IIX + IIY + IIZ + YZI + YZX - YZY - YZZ + ZYI + ZYX - ZYY - ZYZ - XXI - XXX + XXY + XXZ.$$
Then:
1. **Exact Norm:** $\|x^*\|_2^2 = 15$ (`xStar_norm_sq` in `Stab3Purity/Stab1080.lean`).
2. **Facet Bound on $\mathrm{STAB}_3$:** Exhaustive pure-kernel verification over all `135` Lagrangian subspaces $\times$ `8` sign assignments (`any_valid_triple_overlap_le_one`, `xStar_dot_blochVec_le_one`) proves
   $$\operatorname{Tr}(W s) = \sum_{a=1}^{63} x^*_a \operatorname{Tr}(s P_a) \le 1 \qquad \forall s \in \mathrm{StabilizerStates}_3,$$
   hence $\operatorname{Tr}(W \sigma) \le 1$ for every $\sigma \in \mathrm{STAB}_3$ (in addition, `verify_exact.py` observes that equality $\operatorname{Tr}(W s) = 1$ is attained on `621` of the `1,080` pure stabilizer states).
3. **Outside Family:** Given any $\varepsilon > 0$, set $\delta := \min\!\left(\frac{1}{10}, 40\varepsilon\right) > 0$ and define
   $$\rho_\delta := \frac{1}{8}\left(I_8 + \frac{1 + \delta}{15} W\right).$$
   Then $\rho_\delta$ is Hermitian with $\operatorname{Tr}(\rho_\delta) = 1$, purity
   $$\operatorname{Tr}(\rho_\delta^2) = \frac{1 + \frac{(1 + \delta)^2}{15}}{8} = \frac{2}{15} + \frac{2\delta + \delta^2}{120} \le \min\!\left(\frac{1}{7},\; \frac{2}{15} + \varepsilon\right),$$
   which implies $\rho_\delta \succeq 0$ (any $8 \times 8$ Hermitian trace-1 matrix with $\operatorname{Tr}(\rho^2) \le \frac{1}{7}$ is PSD by Cauchy–Schwarz on its non-minimum eigenvalues: `posSemidef_of_trace_one_purity_le_one_seventh`). Finally,
   $$\operatorname{Tr}(W \rho_\delta) = \frac{1 + \delta}{15}\|x^*\|_2^2 = 1 + \delta > 1,$$
   so $\rho_\delta \notin \mathrm{STAB}_3$. $\square$
