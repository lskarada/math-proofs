# Sharp Degree Thresholds and Machine-Checked Certificates for the Recht–Ré Noncommutative AM-GM Conjecture

**Author:** Lance Skarada  
**Lean 4 Spec:** [`Challenge.lean`](Challenge.lean) (79 lines, 6 intentional specification holes) · **Verified Proofs:** [`Solution.lean`](Solution.lean) (`v4.36.0`, 5 distinct Lean 4 kernels in 6 checks, 0 `sorry` and 0 `native_decide` in `Solution.lean` and `RechtReAMGM/*.lean`)

---

## 1. Problem Statement and Landscape

Given integers $n \ge m \ge 1$, a dimension $d \ge 1$, and positive semidefinite (PSD) matrices $A_1, \dots, A_n \in \mathbb{k}^{d \times d}$ ($\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$) with average $\bar{A} := \frac{1}{n} \sum_{i=1}^n A_i \preceq I_d$, define the without-replacement $m$-fold product sum and its normalized average:
$$W_{n,m}(A) := \sum_{\substack{1 \le j_1, \dots, j_m \le n \\ \text{distinct}}} A_{j_1} \cdots A_{j_m}, \qquad S_{n,m}(A) := \frac{(n-m)!}{n!} W_{n,m}(A).$$

Because reversing $(j_1, \dots, j_m) \mapsto (j_m, \dots, j_1)$ conjugates each product, $W_{n,m}(A)$ and $S_{n,m}(A)$ are Hermitian whenever every $A_i$ is Hermitian. Recht and Ré (COLT 2012) conjectured $\lVert S_{n,m}(A) \rVert_{\mathrm{op}} \le 1$, equivalently $-I_d \preceq S_{n,m}(A) \preceq I_d$.

Define the exact two-sided and upper-side validity thresholds at degree $m$:
- $n^*(m)$: smallest $n_0 \ge m$ such that $-I_d \preceq S_{n,m}(A) \preceq I_d$ holds for all $n \ge n_0$, all $d \ge 1$, and all PSD $A_1, \dots, A_n$ with $\bar{A} \preceq I_d$.
- $n^*_+(m)$: smallest $n_0 \ge m$ such that the positive-side bound $S_{n,m}(A) \preceq I_d$ holds for all $n \ge n_0$ and all $d \ge 1$.

### Prior State vs. This Work

| Degree $m$ | Prior Failures | Prior Sufficiency | This Work (6-Kernel Lean 4 Verified) |
| :---: | :--- | :--- | :--- |
| $1, 2, 3$ | None | All $n \ge m$ (Recht–Ré 2012; Israel–Krahmer–Ward 2016; Zhang 2018; Lai–Lim 2020) | Unchanged ($n^*(m) = n^*_+(m) = m$) |
| $4$ | None | $n \ge 8$ (Zhong, Oct 2026, `arXiv:2610.04874`); numerical SDP at $n \in \{4,5\}$ | **All $n \ge 4$** over $\mathbb{R}$ & $\mathbb{C}$ — exact $n^*(4) = n^*_+(4) = 4$ |
| $5$ | $(5,5)$ lower (Lai–Lim 2020; De Sa 2020) | $n \ge 18$ (Zhong 2026) | **All $n \ge 6$** two-sided + **all $n \ge 5$ upper** ($\mathbb{R},\mathbb{C}$) + $3\times 3$ $(5,5)$ lower CE — **exact $n^*(5) = 6$, $n^*_+(5) = 5$** |
| $6$ | None formally certified | $n \ge 18$ (Zhong 2026) | **$6\times 6$ $(7,6)$ lower CE** ($n^*(6) \ge 8$) + **$6\times 6$ $(6,6)$ upper CE** (exact first upper failure; $n^*_+(6) \ge 7$) |

---

## 2. Main Theorems

For $M \in \mathbb{k}^{d \times d}$ and $v \in \mathbb{k}^d$, write $q(M, v) := \operatorname{Re}(v^* M v)$ and $(n)_m := n(n-1)\cdots(n-m+1)$. Each theorem below is formalized verbatim in [`Challenge.lean`](Challenge.lean).

1. **Theorem 1 (`recht_re_deg4_all_n`):** For all $d \ge 1$, $n \ge 4$, $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, PSD $A_1, \dots, A_n$ with $\sum_i A_i \preceq n I_d$, and $v \in \mathbb{k}^d$:
   $$-(n)_4\, q(I_d, v) \le q(W_{n,4}(A), v) \le (n)_4\, q(I_d, v).$$
2. **Theorem 2a (`recht_re_deg5_all_n_ge_6`):** For all $d \ge 1$, $n \ge 6$, $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, and PSD $A_i$ with $\sum_i A_i \preceq n I_d$:
   $$-(n)_5\, q(I_d, v) \le q(W_{n,5}(A), v) \le (n)_5\, q(I_d, v).$$
3. **Theorem 2b (`recht_re_deg5_all_n_upper`):** For all $d \ge 1$, $n \ge 5$ (including $(5, 5)$!), $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$, and PSD $A_i$ with $\sum_i A_i \preceq n I_d$:
   $$q(W_{n,5}(A), v) \le (n)_5\, q(I_d, v).$$
4. **Theorem 2c (`recht_re_deg5_n5_counterexample`):** There exist $3 \times 3$ real symmetric PSD matrices $A_1, \dots, A_5$ with $\sum_{i=1}^5 A_i \preceq 5 I_3$ and $v \in \mathbb{R}^3$ achieving
   $$\frac{-q(W_{5,5}(A), v)}{5!\, q(I_3, v)} = \frac{5214660161032545371151}{5098941413234782131200} \approx 1.02269466 > 1.$$
   Combined with Theorem 2a, $n^*(5) = 6$.
5. **Theorem 3a (`recht_re_deg6_n7_counterexample`):** There exist $6 \times 6$ real symmetric PSD matrices $A_1, \dots, A_7$ with $\sum_{i=1}^7 A_i \preceq 7 I_6$ and $v \in \mathbb{R}^6$ achieving
   $$\frac{-q(W_{7,6}(A), v)}{(7)_6\, q(I_6, v)} = \frac{674077076066023290858240913}{645401063224837915140096000} \approx 1.04443131 > 1.$$
   Hence $n^*(6) \ge 8$.
6. **Theorem 3b (`recht_re_deg6_n6_upper_counterexample`):** There exist $6 \times 6$ real symmetric PSD matrices $A_1, \dots, A_6$ with $\sum_{i=1}^6 A_i \preceq 6 I_6$ and $v \in \mathbb{R}^6$ achieving
   $$\frac{q(W_{6,6}(A), v)}{6!\, q(I_6, v)} = \frac{183988692084568179504922242025351}{180255428014451040842367481528320} \approx 1.02071097 > 1.$$
   Combined with Theorems 1 and 2b and prior $m \le 3$ bounds, $m = 6$ is the exact first degree where $S_{n,m}(A) \preceq I_d$ fails.

---

## 3. All-$n$ Artin–Wedderburn ncSOS Proofs ($m = 4, 5$)

### 3.1 Rescaling and Constant-Size Block Decomposition

Set $X_i := \frac{1}{n} A_i$ and $B := I_d - \sum_{i=1}^n X_i$, so $X_i \succeq 0$, $B \succeq 0$, and $W_{n,m}(A) = n^m W_{n,m}(X)$. Proving $s\, S_{n,m}(A) \preceq I_d$ ($s \in \{+1, -1\}$) becomes certifying
$$F_{n,m,s}(X) := I_d - s \frac{n^m}{(n)_m} W_{n,m}(X) \succeq 0$$
as a Hermitian noncommutative sum of squares (ncSOS) in the quadratic module generated by $\{I_d, X_1, \dots, X_n, B\}$.

Restricting to half-degree-2 words $\{I_d, X_i, X_i X_j\}$ yields a total-degree-5 ncSOS ansatz. Under $S_n$ permutation symmetry, the Gram matrices decompose into **12 constant-size Artin–Wedderburn blocks** whose dimensions are independent of $n$ (103 upper-triangular Gram variables total):
- $G_0$ (middle factor $I_d$) and $G_B$ (middle factor $B$): each splits into $S_n$-isotypic blocks of sizes `[4, 4, 1, 1]`.
- $G_A$ (middle factor $X_{i_0}$, summed over $i_0$): splits into $S_{n-1}$-isotypic blocks of sizes `[8, 6, 1, 1]`.

On the upper side ($s = +1$), the commuting assignment $X_i = \frac{1}{n} I_d$ achieves $F_{n,m,+1}(X) = 0$; shifting the trivial basis polynomials to vanish at $X_i = \frac{1}{n} I_d$ performs an exact 1-D facial reduction (row/column 0 of `G0_b0` and `GA_b0` vanish identically). In the rescaled coordinates $X_i = A_i / n$, all four branches maintain strictly positive minimum Gram eigenvalues all the way to $n \to \infty$ ($\ge 0.09703$), enabling uniform closed-form certificates over $\mathbb{Q}(n)$.

| Block | Group / Rep | Middle $H$ | Size ($s=+1$) | Basis Denom $\mathrm{den}_{T,b}(n)$ | `c4p` | `c4m` | `c5p` | `c5m` |
| :--- | :--- | :---: | :---: | :---: | ---: | ---: | ---: | ---: |
| `G0_b0` | $S_n$ trivial | $I_d$ | 4 (3) | $n$ | 2 | 4 | 1 | 3 |
| `G0_b1` | $S_n$ standard | $I_d$ | 4 (4) | $2n$ | 2 | 3 | 3 | 2 |
| `G0_b2` | $S_n$ sym-2 | $I_d$ | 1 (1) | $2(n-1)(n-2)$ | 1 | 1 | 1 | 1 |
| `G0_b3` | $S_n$ skew-2 | $I_d$ | 1 (1) | $2n$ | 1 | 1 | 1 | 1 |
| `GA_b0` | $S_{n-1}$ trivial | $X_{i_0}$ | 8 (7) | $n^2$ | 3 | 5 | 4 | 4 |
| `GA_b1` | $S_{n-1}$ standard | $X_{i_0}$ | 6 (6) | $2(n-1)$ | 3 | 4 | 3 | 4 |
| `GA_b2` | $S_{n-1}$ sym-2 | $X_{i_0}$ | 1 (1) | $2(n-2)(n-3)$ | 1 | 1 | 1 | 1 |
| `GA_b3` | $S_{n-1}$ skew-2 | $X_{i_0}$ | 1 (1) | $2(n-1)$ | 1 | 1 | 1 | 1 |
| `GB_b0` | $S_n$ trivial | $B$ | 4 (4) | $n$ | 2 | 3 | 3 | 1 |
| `GB_b1` | $S_n$ standard | $B$ | 4 (4) | $2n$ | 2 | 3 | 2 | 2 |
| `GB_b2` | $S_n$ sym-2 | $B$ | 1 (1) | $2(n-1)(n-2)$ | 1 | 1 | 1 | 1 |
| `GB_b3` | $S_n$ skew-2 | $B$ | 1 (1) | $2n$ | 1 | 1 | 1 | 1 |
| **Total** | **12 blocks** | | | **92 pure-kernel DD pieces** | **20** ($n\ge 4$) | **28** ($n\ge 4$) | **22** ($n\ge 5$) | **22** ($n\ge 6$) |

### 3.2 Zero-Division Parametric Certificates & Pure-Kernel Congruence DD

Clearing the basis denominators via $\mathrm{LCM}(n) := 4 n^4 (n-1)^2 (n-2)^2 (n-3)^2$ and the certificate denominators
$$D_4(n) := 720{,}000\, n^2 (n-1)^2 (n-2)^2 (n-3), \qquad D_5(n) := 1{,}440{,}000\, n^2 (n-1)^2 (n-2)^2 (n-3)(n-4)$$
yields exact integer-polynomial Gram matrices $Y^{(b)}(n) \in \mathbb{Z}[n]^{k_b \times k_b}$ of degree $\le 7$ ($m=4$) and $\le 8$ ($m=5$), with zero poles on $n \ge n_0$. Under Hermitian reversal and $S_n$-invariance, the $\sum_{L=0}^5 B_L = 76$ set-partition words of length $\le 5$ collapse to 51 canonical quadratic forms, and all four certificates (`c4p`, `c4m`, `c5p`, `c5m`) satisfy the resulting polynomial identity in $\mathbb{Z}[n]^{51}$ with exact residual `0/51`.

To certify $Y^{(b)}(n) \succeq 0$ for every integer $n \ge n_0$ purely in the kernel without floating-point arithmetic or square roots, each block is partitioned into at most 5 regimes (infinite tails via `checkTailDD` in $t = n - N_0 \ge 0$, finite intervals via `checkIntervalDD` in bivariate Bernstein coordinates $u = n - a, w = b - n$, and single integers via `checkPointDD`) and whitened by an invertible constant lower-triangular integer matrix $C$ so that $W(n) := C Y^{(b)}(n) C^\top$ is coefficient-wise diagonally dominant. Writing $W_{ij} = W_{ij}^+ - W_{ij}^-$ completes the square identically:
$$\sum_{i,j} W_{ij}\, q(Q_i^* H Q_j, v) = \sum_i \Bigl(W_{ii} - \sum_{j \neq i}(W_{ij}^+ + W_{ij}^-)\Bigr) q(Q_i^* H Q_i, v) + \sum_{i < j} W_{ij}^+\, q((Q_i + Q_j)^* H (Q_i + Q_j), v) + \sum_{i < j} W_{ij}^-\, q((Q_i - Q_j)^* H (Q_i - Q_j), v) \ge 0.$$

---

## 4. Noncommutative Inclusion-Exclusion & Explicit Counterexamples

### 4.1 Noncommutative Inclusion-Exclusion (`distinctWordSum_eq_ie`)

To evaluate $W_{7,6}(A)$ inside the Lean kernel without expanding $(7)_6 = 5{,}040$ noncommutative products, we formalize and apply the general ring identity:
$$\sum_{\substack{1 \le j_1, \dots, j_m \le n \\ \text{distinct}}} A_{j_1} \cdots A_{j_m} = \sum_{k=1}^{m} (-1)^{m-k} \binom{n - k}{m - k} \sum_{\substack{U \subseteq \{1,\dots,n\} \\ |U| = k}} \left(\sum_{r \in U} A_r\right)^m.$$

*Proof.* Expanding $(\sum_{r \in U} A_r)^m$ into all maps $f : \{1,\dots,m\} \to \{1,\dots,n\}$ with image size $s = |\operatorname{im}(f)| \in \{1,\dots,m\}$, the coefficient of $f$ on the right-hand side is
$$\sum_{k=s}^{m} (-1)^{m-k} \binom{n - k}{m - k} \binom{n - s}{k - s} = \binom{n - s}{m - s} \sum_{j=0}^{m-s} (-1)^{m-s-j} \binom{m - s}{j} = \mathbf{1}_{s = m}.$$
At $(7, 6)$, this reduces $5{,}040$ matrix products to at most $2^7 - 2 = 126$ subset matrix-vector power evaluations.

### 4.2 Exact $3 \times 3$ Real Counterexample at $(5, 5)$ (`ce55`, Theorem 2c)

Set $A_k := \frac{1}{1004} M_k \in \mathbb{R}^{3 \times 3}$ for $k = 1, \dots, 5$ and $v := (-851, -453, -265)^\top$, where:
```text
M1 = [[1967, -132, -130], [-132,  255, -368], [-130, -368,  593]]
M2 = [[ 246,  532,  377], [ 532, 1502,  398], [ 377,  398, 1108]]
M3 = [[1179, -313,  770], [-313,  442,  316], [ 770,  316, 1265]]
M4 = [[1100,  610, -578], [ 610, 1345, -110], [-578, -110,  351]]
M5 = [[ 518, -698, -439], [-698, 1467, -236], [-439, -236, 1693]]
```
Each $M_k$ and $5020 I_3 - \sum_{k=1}^5 M_k$ is strictly positive definite (certified by `checkPointDD`), and $v^\top W_{5,5}(A) v / (120 \lVert v \rVert_2^2) = -5214660161032545371151 / 5098941413234782131200 \approx -1.02269466 < -1$.

### 4.3 Exact $6 \times 6$ Real Counterexamples at $(7, 6)$ and $(6, 6)$ (`ce76`, `ce66u`)

Both $6 \times 6$ real symmetric witnesses use the real block embedding
$$\Phi(X + iY) := \begin{pmatrix} X & -Y \\ Y & X \end{pmatrix} \in \mathbb{R}^{6 \times 6}, \qquad A_k := \frac{1}{\mathrm{den}_{\mathrm{eff}}} \Phi(X_k + iY_k),$$
where $X_k \in \mathbb{Z}^{3 \times 3}$ is symmetric and $Y_k \in \mathbb{Z}^{3 \times 3}$ is skew-symmetric.

**$(7, 6)$ lower witness (`ce76`, Theorem 3a):** $\mathrm{den}_{\mathrm{eff}} = 1004$, $v = (236, 745, 217, -103, 575, -34)^\top$, ratio `1.04443131`:
```text
X1 = [[ 301,  398,  -59], [ 398, 1916,  -25], [ -59,  -25,  251]]   Y1 = [[   0,  275,  -24], [-275,    0, -488], [  24,  488,    0]]
X2 = [[1015, -911, -296], [-911, 1089,  433], [-296,  433, 1178]]   Y2 = [[   0,   63, -186], [ -63,    0, -310], [ 186,  310,    0]]
X3 = [[ 993,  751,  336], [ 751,  813,  685], [ 336,  685,  893]]   Y3 = [[   0,  -90,  -95], [  90,    0,  -79], [  95,   79,    0]]
X4 = [[1255,  -53,  -88], [ -53,  492,   93], [ -88,   93, 1804]]   Y4 = [[   0,  719,  202], [-719,    0,  404], [-202, -404,    0]]
X5 = [[1042, -135,  385], [-135,  855,  106], [ 385,  106,  726]]   Y5 = [[   0, -895, -160], [ 895,    0,  543], [ 160, -543,    0]]
X6 = [[ 575,  -85,  -41], [ -85, 1445, -806], [ -41, -806,  755]]   Y6 = [[   0,   45,  202], [ -45,    0,  504], [-202, -504,    0]]
X7 = [[1833,   36, -237], [  36,  405, -486], [-237, -486, 1407]]   Y7 = [[   0, -117,   62], [ 117,    0, -573], [ -62,  573,    0]]
```

**$(6, 6)$ upper witness (`ce66u`, Theorem 3b):** $\mathrm{den}_{\mathrm{eff}} = 10004$, $v = (867, 133, 241, 0, -374, -178)^\top$, ratio `1.02071097`:
```text
X1 = [[20957,  1614,   4698], [ 1614,  5324,  -4582], [  4698,  -4582,  5757]]   Y1 = [[    0, 10436, -9926], [-10436,     0, -3104], [  9926,  3104,     0]]
X2 = [[13140, -6867, -10970], [-6867,  3915,   6610], [-10970,   6610, 11533]]   Y2 = [[    0, -2062, -5581], [  2062,     0,  1195], [  5581, -1195,     0]]
X3 = [[ 3180, -5471,   5511], [-5471, 11817, -12613], [  5511, -12613, 13634]]   Y3 = [[    0, -2761,  3600], [  2761,     0, -1410], [ -3600,  1410,     0]]
X4 = [[ 5448,  7863,  -2975], [ 7863, 19503,    493], [ -2975,    493,  4440]]   Y4 = [[    0, -6661, -3915], [  6661,     0, -9290], [  3915,  9290,     0]]
X5 = [[16232,   438,    501], [  438,  1361,   4423], [   501,   4423, 14448]]   Y5 = [[    0,  4676, 15304], [ -4676,     0,   268], [-15304,  -268,     0]]
X6 = [[ 1055,  2424,   3235], [ 2424, 18090,   5667], [  3235,   5667, 10199]]   Y6 = [[    0, -3628,   517], [  3628,     0, 12342], [  -517,-12342,     0]]
```

---

## 5. Open Questions & Provenance

- **Exact $n^*(6)$ and $n^*_+(6)$:** Combined with Zhong (`arXiv:2610.04874`), $n^*(6) \in [8, 18]$ and $n^*_+(6) \in [7, 18]$. Exploratory PyTorch search at $(8, 6)$ maxed out at `0.961587 < 1` on the lower side (and `1.000000` on the upper side at $(7, 6)$ and $(8, 6)$), suggesting $n^*(6) \in \{8, 9\}$ and $n^*_+(6) = 7$.
- **Higher-$m$ scaling:** An exploratory PyTorch probe also found a lower-bound failure at $(10, 8)$ (`d = 3`, ratio `1.0150 > 1`), indicating $n^*(8) \ge 11$. Determining whether $n^*(m)$ grows linearly or quadratically in $m$ remains open.
- **Provenance:** Problem selection, specification design, 5-kernel (6-check) zero-`native_decide` audit gates, and review were directed by Lance Skarada; AI assistants (Google Antigravity / Gemini) assisted with numerical SDP/PyTorch exploration, SymPy rational certificate extraction, and Lean 4 formalization. All six theorems are mechanically verified from [`Challenge.lean`](Challenge.lean) across 5 distinct Lean 4 kernels in 6 checks (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`).
