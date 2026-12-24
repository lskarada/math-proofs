# Mathematical Proof: Data Selection for Mean Estimation (COLT 2025 Question 1)

**Author:** Lance Skarada  
**Formalization:** Pure-kernel Lean 4 (`v4.36.0`), [`MathStudio/Specs/`](MathStudio/Specs/) & [`MathStudio/Solutions/`](MathStudio/Solutions/)

---

## 1. Problem Statement & Prior Work

Let $D = (x_1, \dots, x_N) \subset \mathbb{R}^d$ ($N \ge 1$) be a nonempty finite multiset. Define the squared-error loss of a point $h \in \mathbb{R}^d$ and its optimal value at the empirical mean $\bar x = \frac{1}{N}\sum_{k=1}^N x_k$:
$$L_D(h) := \frac{1}{N} \sum_{k=1}^N \|x_k - h\|_2^2, \qquad L_D^\star := \min_{h \in \mathbb{R}^d} L_D(h) = L_D(\bar x).$$
For any integer selection budget $n \ge 1$, the optimal $n$-point mean-selection loss (allowing repetition) and its worst-case approximation ratio are
$$L_D^\star(n) := \min_{z_1, \dots, z_n \in D} L_D\!\left(\frac{1}{n}\sum_{t=1}^n z_t\right), \qquad F(d, n) := \sup_{\substack{D \subset \mathbb{R}^d \\ 1 \le |D| < \infty,\; L_D^\star > 0}} \frac{L_D^\star(n)}{L_D^\star}.$$

By the bias–variance identity $L_D(h) = L_D^\star + \|h - \bar x\|_2^2$, determining $F(d, n)$ is equivalent to determining the smallest constant $C = F(d, n) - 1$ such that every centered finite multiset $D \subset \mathbb{R}^d$ with $\bar x = 0$ contains $n$ points $z_1, \dots, z_n \in D$ satisfying $\|\frac{1}{n}\sum_{t=1}^n z_t\|_2^2 \le C \, L_D^\star$.

*Prior work.* Hanneke, Moran, Shlimovich, and Yehudayoff (*COLT 2025*, PMLR 291:6225–6229 / `arXiv:2504.14572`, Question 1) introduced the problem, proved $F(1, n) = \frac{2n}{2n-1}$ for all $n \ge 1$, and established the dimension-independent bound $F(d, n) \le 1 + \frac{1}{n}$. Samuil Petkov (`hexagon:2611.00511v1`, Nov 2026) resolved the planar row $d = 2$, proving $F(2, n) = \frac{2n}{2n-1}$ for all $n \ge 2$.

---

## 2. Certified Theorems Across Four Regimes

All theorems below are formalized end-to-end in pure-kernel Lean 4 (`v4.36.0`) with zero `sorry`, zero `native_decide`/`bv_decide`, and standard axioms `[propext, Quot.sound, Classical.choice]` only.

### 2.1 Sharp Dimensional Phase Transition ($d = 3 \leftrightarrow d = 4$, `PS1B_PhaseTransition`)
- **All $d \le 3$, all $n \ge 2$ (`mean_selection_d3_upper`, `mean_selection_lower`):**
  $$F(d, n) = \frac{2n}{2n - 1} \qquad (\forall d \in \{1, 2, 3\},\; \forall n \ge 2).$$
- **Universal breakdown for all $d \ge 4$, all $n \ge 2$ (`mean_selection_d4_breakdown`):** For every $d \ge 4$ and $n \ge 2$, an explicit $N = 4n(2n-1)$-point 1-vs-4 asymmetric weighted hybrid simplex in $\mathbb{R}^4$ (zero-padded to $\mathbb{R}^d$) satisfies
  $$F(d, n) \ge \frac{2n}{2n - 1} + \frac{4(n - 1)}{(2n - 1)(2n - 3)(4n - 3)(4n - 1)} > \frac{2n}{2n - 1}.$$
  Hence $F(d, n) = \frac{2n}{2n - 1} \iff d \le 3$ for every $n \ge 2$.

### 2.2 Complete $n = 2$ Column (`PS1_COLT25_MeanSelection`)
- **All $d \ge 1$ (`mean_selection_n2_upper`, `mean_selection_n2_lower`):**
  $$F(d, 2) = \max\!\left(\frac{4}{3},\; \frac{3d - 1}{2d}\right).$$
  The 1D two-point multiset $\{0, 0, 0, e_0\}$ is extremal for $d \le 3$ ($F = 4/3$), and the regular $d$-simplex takes over at $d_0(2) = 3$.

### 2.3 Complete $n = 3$ Column & Exact Irrationality (`PS1D_ColumnN3_Exact`)
Combining with `PS1B_PhaseTransition` ($d \le 3$) determines $F(d, 3)$ for **every** dimension $d \ge 1$:
$$F(d, 3) = \begin{cases}
\dfrac{6}{5} = 1.20000000 & d \in \{1, 2, 3\}, \\[8pt]
\dfrac{47 - \sqrt{13}}{36} \approx 1.20540135 & d = 4, \\[8pt]
\dfrac{61 - 2\sqrt{10}}{45} \approx 1.21500988 & d = 5, \\[8pt]
\dfrac{4d - 2}{3d} = 1 + \dfrac{d - 2}{3d} & d \ge 6.
\end{cases}$$
In particular, $F(4, 3) \in \mathbb{Q}(\sqrt{13})$ and $F(5, 3) \in \mathbb{Q}(\sqrt{10})$ are **genuinely irrational**, attained asymptotically by rational approximations to the 1-vs-$d$ weighted hybrid simplex ($w^* = \frac{35 - 2\sqrt{13}}{69}$ for $d = 4$, $w^* = \frac{56 - 5\sqrt{10}}{111}$ for $d = 5$), before the regular $d$-simplex takes over sharply at $d_0(3) = 6$.

### 2.4 Universal High-Dimensional Regular-Simplex Law (`PS1C_LargeD_Simplex`)
- **All $n \ge 2$, all $d \ge 400 n^4$ (`mean_selection_largeD_upper`, `mean_selection_regSimplex_lower`):**
  $$F(d, n) = 1 + \frac{d + 1 - n}{d n}.$$
  The matching lower bound holds for all $d \ge n \ge 2$ via the explicit regular $d$-simplex ($d + 1$ vertices in $\mathbb{R}^d$).

---

## 3. Proof Architecture

1. **Carathéodory Support Reduction (`MathStudio/Lib/SupportReduction.lean`):** Any centered finite multiset $D \subset \mathbb{R}^d$ admits sparse probability weights $p$ on at most $d + 1$ points $y_0, \dots, y_d \in D$ with $\sum_i p_i y_i = 0$ and $\sum_i p_i \|y_i\|_2^2 \le L_D^\star$. This reduces every upper bound to exhibiting a probability distribution over $n$-tuples from $\{0, \dots, d\}$ whose expected squared average norm is at most $(F(d, n) - 1)\sum_i p_i \|y_i\|_2^2$.
2. **Upward Star Identity + Merge-Two Unbiased Splitting (`PS1B`):** Whenever $\sum_i \lfloor \frac{n^2}{n-1} p_i \rfloor \ge n - 1$, weighting the $m$ star tuples $(k + e_i)/n$ by $W_i = \frac{n^2 p_i - (n-1)k_i}{2n-1} \ge 0$ closes the exact $\frac{1}{2n-1}$ bound in one algebraic identity (resolving all $m \le 3$ and $(m = 4, n = 2)$ immediately). For the remaining 3D octahedron regime ($m = 4$, $n \ge 3$), merging the two heaviest weights $(p_0, p_1)$, applying the 3-point Upward Star, and splitting counts back via 1D unbiased rounding spends strictly less variance than the merge saves.
3. **Zero-Gap Dual Decomposition & Pure-Kernel Reflection (`PS1D`):** Sorting $p_0 \ge \dots \ge p_d$, a sequence of exact dual certificates (Upward Star, Two-Heavy, Uncapped Pin-0, Three-Heavy, exact irrational hybrid-simplex duals for $d = 4, 5$, and capped Pin-0 + tilted symmetric triples for $d \ge 6$) closes the entire $n = 3$ column. For $d \in \{6, 7, 8, 9\}$, bivariate polynomial positivity is certified via pure-kernel `Nat`-pair Bernstein reflection (`PS1D_PolyReflect.lean`) without `native_decide`.
4. **Linearly Tilted Elementary-Symmetric Dual (`PS1C`):** For $d \ge 400 n^4$, heavy-vertex distributions ($p_{i_0}^2 \ge 1/d$) close by mixing copies of $y_{i_0}$ with i.i.d. residual draws; flat-weight distributions ($\max_i p_i \le \frac{1}{20 n^2}$) close via distinct $n$-subset weights
   $$W_S = \left(1 + \gamma^* \sum_{a \in S} p_a\right)\prod_{i \in S} p_i, \qquad \gamma^* = \frac{2 m (n - 1)}{m - 2 n^2},$$
   whose exact generating-function expansion cancels the first-order deviation at uniformity ($\Phi_0(1/m) = \Phi_0'(1/m) = 0$) with strictly positive quadratic curvature dominating all cross-terms and remainders.

---

## 4. Remaining Open Frontier

For $n \ge 4$ and $4 \le d < 400 n^4$, the exact values of $F(d, n)$ and the sharp regular-simplex takeover threshold $d_0(n)$ remain open.
