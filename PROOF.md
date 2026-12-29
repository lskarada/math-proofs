# Sharp Degree Thresholds and Machine-Checked Certificates for the Recht–Ré Noncommutative AM-GM Conjecture

[Eriksson’s related paper, Theorems 1.1–1.4](https://airr.science/papers/ARR-2026-19FR723G7D8K9VWA/) also addresses degrees four and five. [A separate version](https://airr.science/papers/ARR-2026-45YXX5MHPT9RQB27/) was withdrawn in its favor.

Use $(n,m)$ for the number of matrices and the product length. The [anonymous exact-certificate package](https://github.com/ipitchford/exact-low-length-recht-re-inequalities#main-mathematical-results) reports both degree-four bounds for $n\ge4$, the degree-five upper bound for $n\ge5$ and the lower bound for $n\ge6$ with failure at five. Its normalization divides the ordered sum by the falling factorial. The [updated package](https://zenodo.org/records/22037371) also reports these overlapping bounds. Eriksson's [degree-four and five working paper](https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/) reports related results and supporting Lean work. His [degree-six follow-up, Theorem 1 on the landing page and Theorem 1.1(a) in the PDF](https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/versions/v1/) claims a two-sided threshold of eight and lower failures at six and seven. Its seven-matrix example uses dimension seven. This project gives a dimension-six lower witness at $(7,6)$ and an **upper** failure at $(6,6)$. The latter has the opposite sign from a lower failure. These references describe claims, without certifying their proofs or establishing priority.

[JD Jones’s signed diagonal example](https://github.com/JD-Jones-ASES/rr-exact/blob/141bddb9f263aa99c0c6a8be4af469389d2afca2/RRExact/Canonical.lean) also gives a real dimension-three lower failure at $(5,5)$. In `RRExact.real_counterexample`, scaling each matrix by $1/20$ takes the sum from $100I$ to $5I$. The normalized average has entry $-3305280/20^5=-10329/10000$ in coordinate zero. That sign gives the lower violation. [Zhong’s sine criterion](https://arxiv.org/abs/2610.04874) already covers degree four at $n=7$, since $7\sin^2(\pi/8)>1$.

Eriksson’s [separate octahedral construction](https://github.com/lluiseriksson/recht-re-upper-threshold-m6-bargmann-galois-fourier) also gives an **upper** violation for six matrices at length six. Its complex dimension-three witness has ratio $81/80$ and realifies to dimension six. Our real dimension-six example has a different ratio. [Bailian He, Theorems 1.2–1.4, Table 2 and §11](https://zenodo.org/records/25621995) reports the overlapping degree-four and degree-five results, degree-six lower failures at six and seven, upper failure at six, and supporting Lean work. His stated lower failure at seven applies in dimensions at least seven. Our witness for that sign uses dimension six. The degree-six proof here uses He's construction, as detailed below.

[Dominic de Vries, Theorem 2 and Corollary 3](https://github.com/Horizonfocus/recht-re-m4/blob/4982457e69fa06d47fd0da4cc7278977f7316b86/paper/recht-re-m4.pdf) gives exact degree-four certificates at $n=4,5,6,7$ with sharper lower constants. The real result for all $n\ge4$ follows with [Zhong, Theorem 1.2](https://arxiv.org/pdf/2610.04874v1#page=3) for $n\ge8$. [Eriksson’s Theorem 1.1](https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/) gives both signs under the sufficient condition $n\ge\csc^2(\pi/(2m))$, including $(n,m)=(7,4)$ and $(11,5)$.

[Eren Ercan, Theorem 1.4(ii) and §7](https://hexagonmath.org/pdf/2612.08401v1) gives real lower violations in dimension $n$, including $(n,m)=(5,5),(6,6),(7,6)$. At $(7,6)$ that construction uses dimension seven. The present lower witness uses six. At $(6,6)$ our witness violates the upper bound. In [Eriksson’s octahedral Lean source](https://github.com/lluiseriksson/recht-re-upper-threshold-m6-bargmann-galois-fourier/blob/a1158dd9f8f29f12bc820f164b0fc48e5445b8b8/lean/RechtReUpperThreshold.lean), `real_oct_witness_complete` checks integer matrix properties and `oct_dp_bridge_and_exact_720` checks the ordered sum over 720 tuples. Those checks are ingredients of the real upper counterexample. Our declaration quantifies over real matrices and a real vector.

The [HABAI182 Lean project](https://github.com/HABAI182/recht-re-m4/tree/36cd145e87dd2099d10a62d882464832fb299ac5/AutoMath) includes `target_proof` declarations for `RechtRe4`, `RechtRe5`, `RechtRe5Upper` and `RechtRe6`. For positive dimensions these concern complex matrices. Under the sum bound here, the mean is a positive contraction. Reversing each word shows that the distinct-word average is Hermitian, so the operator norm bounds give both signs. The degree-five upper result at five matrices supplies the remaining upper endpoint. At length six the project gives upper failure at six matrices for complex dimension at least three and lower failure at seven for complex dimension at least seven. The latter statement does not imply the real dimension-six witness here. The degree-six proofs here adapt He's certificates and part of the Lean code. The links to other upstream theorems describe their stated scope.

**Author:** Lance Skarada  
**Formalization.** [Statement](Challenge.lean) and [Lean proof](Solution.lean). See the [verification notes](README.md) for version details.

---

## 1. Problem Statement and Landscape

Given integers $n \ge m \ge 1$, a dimension $d \ge 1$, and positive semidefinite (PSD) matrices $A_1, \dots, A_n \in \mathbb{k}^{d \times d}$ ($\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$) with average $\bar{A} := \frac{1}{n} \sum_{i=1}^n A_i \preceq I_d$, define the without-replacement $m$-fold product sum and its normalized average:
$$W_{n,m}(A) := \sum_{\substack{1 \le j_1, \dots, j_m \le n \\ \text{distinct}}} A_{j_1} \cdots A_{j_m}, \qquad S_{n,m}(A) := \frac{(n-m)!}{n!} W_{n,m}(A).$$

Because reversing $(j_1, \dots, j_m) \mapsto (j_m, \dots, j_1)$ takes the adjoint of each product, $W_{n,m}(A)$ and $S_{n,m}(A)$ are Hermitian whenever every $A_i$ is Hermitian. Recht and Ré (COLT 2012) conjectured $\lVert S_{n,m}(A) \rVert_{\mathrm{op}} \le 1$, equivalently $-I_d \preceq S_{n,m}(A) \preceq I_d$.

Define the exact two-sided and upper-side validity thresholds at degree $m$:
- $n^*(m)$: smallest $n_0 \ge m$ such that $-I_d \preceq S_{n,m}(A) \preceq I_d$ holds for all $n \ge n_0$, all $d \ge 1$, and all PSD $A_1, \dots, A_n$ with $\bar{A} \preceq I_d$.
- $n^*_+(m)$: smallest $n_0 \ge m$ such that the positive-side bound $S_{n,m}(A) \preceq I_d$ holds for all $n \ge n_0$ and all $d \ge 1$.

### Scope of the formal results

The Lean statements cover both signs at degrees four, five and six. The degree-six upper bound and lower bound use distinct starting values. Earlier and higher degrees are outside this development.

## 2. Main Theorems

For $M \in \mathbb{k}^{d \times d}$ and $v \in \mathbb{k}^d$, write $q(M, v) := \operatorname{Re}(v^* M v)$ and $(n)_m := n(n-1)\cdots(n-m+1)$. [Challenge.lean](Challenge.lean) states the bounds as inequalities for every vector. The three existential statements assert strict violations. The fractions below describe specific witnesses in [Part4_Counterexamples.lean](RechtReAMGM/Part4_Counterexamples.lean). The threshold statements are mathematical consequences.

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
7. **Theorem 3c (`recht_re_m6_upper`).** Under the hypotheses of §1, at $m=6$ the upper bound holds for $n\ge7$.
   $$q(W_{n,6}(A),v) \le (n)_6 q(I_d,v).$$
8. **Theorem 3d (`recht_re_m6_lower`).** Under the same hypotheses at $m=6$ the lower bound holds for $n\ge8$.
   $$-(n)_6 q(I_d,v) \le q(W_{n,6}(A),v).$$

For the upper bound, Theorem 3b excludes every starting value at most six, and Theorem 3c supplies seven. For the lower bound, Theorem 3a excludes every starting value at most seven, and Theorem 3d supplies eight. Thus $n^*_+(6)=7$ and $n^*(6)=8$. The same real matrices and vectors give the same violations over the complex numbers. No lower failure at six is needed for this deduction.

---

## 3. All-$n$ Artin–Wedderburn ncSOS Proofs ($m = 4, 5$)

### 3.1 Rescaling and Constant-Size Block Decomposition

Set $X_i := \frac{1}{n} A_i$ and $B := I_d - \sum_{i=1}^n X_i$, so $X_i \succeq 0$, $B \succeq 0$, and $W_{n,m}(A) = n^m W_{n,m}(X)$. Proving $s\, S_{n,m}(A) \preceq I_d$ ($s \in \{+1, -1\}$) becomes certifying
$$F_{n,m,s}(X) := I_d - s \frac{n^m}{(n)_m} W_{n,m}(X) \succeq 0$$
as a Hermitian noncommutative sum of squares (ncSOS) in the quadratic module generated by $\{I_d, X_1, \dots, X_n, B\}$.

Restricting to half-degree-2 words $\{I_d, X_i, X_i X_j\}$ yields a total-degree-5 ncSOS ansatz. Under $S_n$ permutation symmetry, the certificate uses **12 constant-size block formulas** whose dimensions are independent of $n$ (103 upper-triangular Gram variables total):
- $G_0$ (middle factor $I_d$) and $G_B$ (middle factor $B$): each splits into $S_n$-isotypic blocks of sizes `[4, 4, 1, 1]`.
- $G_A$ (middle factor $X_{i_0}$, summed over $i_0$): uses block sizes `[8, 6, 1, 1]`. At $n=4$ the $S_3$ action can make the `GA_b2` summand vanish. The certificate does not assume that all summands represent nonzero components.

For $s=+1$, setting $X_i=I_d/n$ gives $F_{n,m,+1}(X)=0$. The certificate uses basis polynomials shifted at this point. Positive semidefiniteness follows from the exact rational checks below.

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
Each $M_k$ and $5020 I_3 - \sum_{k=1}^5 M_k$ is positive semidefinite (certified by `checkPointDD`), and $v^\top W_{5,5}(A) v / (120 \lVert v \rVert_2^2) = -5214660161032545371151 / 5098941413234782131200 \approx -1.02269466 < -1$.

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

## 5. Degree-six certificates

### Signed identity

This proof adapts [Bailian He's Lean core](https://github.com/HABAI182/recht-re-m4/tree/36cd145e87dd2099d10a62d882464832fb299ac5/AutoMath/RechtReL7Core) and his [upper](https://github.com/HABAI182/recht-re-m4/blob/36cd145e87dd2099d10a62d882464832fb299ac5/workspace/m6_uniform_cert_U.json) and [lower](https://github.com/HABAI182/recht-re-m4/blob/36cd145e87dd2099d10a62d882464832fb299ac5/workspace/m6_uniform_cert_L.json) certificates. The adapted files carry the MIT notice, copyright 2026 Bailian He. See also [Eriksson's degree-six theorem](https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/versions/v1/) and the [anonymous balanced-family argument](https://github.com/ipitchford/exact-low-length-recht-re-inequalities/tree/v1.0.0-candidate), which supplies the upper bound at multiples of seven and the lower bound at multiples of eight.

Take $(n_0,\sigma)=(7,-1)$ for the upper bound and $(8,+1)$ for the lower. Let $s=n-n_0\ge0$, $N=(n)_6$, $B_i=A_i/n$ for $1\le i\le n$ and $B_0=I-\sum_{i=1}^n B_i$. The hypotheses imply that every $B_i$, including $B_0$, is positive semidefinite. For words $u,v$ of length at most three in the positive indices, write $u(B)$ and $v(B)$ for the corresponding ordered products. The empty product is $I$. The two signed data sets give polynomial kernels $K_i$ and polynomials $Q,R$ satisfying
$$
\sum_{i=0}^n \sum_{u,v} K_i(u,v)\,u(B)^* B_i v(B)
 = QI + R W_{n,6}(B),\qquad Q>0,\qquad R N=\sigma Qn^6.
$$
Here $K_0$ uses the unmarked table and $K_i$ for $i>0$ uses the marked table with $i$ distinguished. Since $W_{n,6}(B)=W_{n,6}(A)/n^6$, the right side equals $Q(I+\sigma S_{n,6}(A))$.

To verify the identity, substitute $B_0=I-\sum_i B_i$ in the unmarked term and use that adjoint reverses a word. A concrete output word fixes the letters on each side of a split, including the middle letter when present. Relabeling ordinary letters in order of first appearance reduces coefficient comparison to the 1,156 equality patterns of lengths zero through seven. The [word identity](RechtReAMGM/DegreeSix/Core/Identity.lean) converts these checks back to the sum over concrete words.

### Positivity

The [certificate theorem](RechtReAMGM/DegreeSix/Core/Certificate.lean) uses two feature decompositions, one for each kind of kernel. The decompositions express the weighted sesquilinear forms as sums of nonnegative forms divided by positive denominators. Each feature family contributes a Gram form with a positive semidefinite coefficient matrix. The proof checks the coefficient identities on 381 unmarked and 1,519 marked word pairs. The [slice lemmas](RechtReAMGM/DegreeSix/SlicesSound.lean) concatenate the checked portions of each list and check that its remaining tail is empty.

Each sign has seven unmarked and seven marked families. In the ordinary case, the coefficient matrices of the family polynomial in $s$ are positive semidefinite. A triangular change of basis gives a symmetric diagonally dominant matrix with nonnegative diagonal, and the diagonal of the change of basis is positive. This certifies positivity before the change of basis. Nonnegative powers of $s$ then give positivity for all $n\ge n_0$.

On the upper side, one marked family has a kernel vector with first coordinate $(s+7)^3>0$. Subtracting a multiple of this vector eliminates the first coordinate of any test vector without changing the quadratic form. The remaining principal minor has size 22. Its positivity is checked separately at $s=0$ and by the coefficients in $s-1$ at every integer $s\ge1$. On the lower side all fourteen families use direct coefficient checks.

### Exact arithmetic and transfer

The [polynomial evaluator](RechtReAMGM/DegreeSix/KroneckerSound.lean) carries both the value at $b=2^{128}$ and a bound on the sum of absolute coefficients. If two values agree and the bounds sum to less than $b$, the difference of the constant terms is a multiple of $b$ of absolute value less than $b$. It vanishes. Dividing the remaining polynomial by the variable and repeating proves coefficient equality up to trailing zeros. For matrix congruences the [balanced decoder](RechtReAMGM/DegreeSix/BalancedSound.lean) uses centered remainders modulo $b$ and the verified bound $b/2$ on entry magnitudes. The [dominance test](RechtReAMGM/DegreeSix/CompactSDDSound.lean) proves the required integer inequalities from these decoded rows.

Thus $I+\sigma S_{n,6}(A)$ is positive semidefinite over the complex numbers. The [upper](RechtReAMGM/DegreeSix/Upper/Transfer.lean) and [lower](RechtReAMGM/DegreeSix/Lower/Transfer.lean) transfer lemmas apply the entrywise complex embedding to the inputs and the slack. This preserves Gram factorizations, ordered products and the real part of quadratic forms. Multiplying by $N>0$ gives precisely the two inequalities in §2, also in dimension zero. The [upper assembly](RechtReAMGM/DegreeSix/Upper/Proof.lean) and [lower assembly](RechtReAMGM/DegreeSix/Lower/Proof.lean) discharge the concrete certificate hypotheses inside Lean.

## 6. Scope and provenance

The exported results concern degrees four, five and six only. The [earlier package](https://github.com/lskarada/math-proofs/tree/b3d6efce0ddc09d79d05053c76ac756a2fc50308/results/recht-re-amgm) contains the first six statements. This revision integrates the two degree-six bounds using the same ordered sum and quadratic form. Lance Skarada directed problem selection, specification and review. Google Antigravity and Gemini assisted with the earlier exploration, certificate extraction and Lean formalization. OpenAI Codex assisted with the degree-six adaptation, verification code, integration and exposition.
