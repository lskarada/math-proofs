# Disproof of Hyers–Ulam Stability for $\delta$-$\omega$-$m$-Star-Convex Functions (Lăchescu–Rovența Problem 1)

[ElonSG’s Trureturing issue 24616](https://github.com/the-omega-institute/trureturing/issues/24616) records an earlier refutation using the square-root modulus on a segment with $m$ approaching one. The issue gives an argument and a plan for formalization. Its existence is evidence of a prior mathematical claim. The present Lean witnesses use different moduli. [DeepMind’s question formalization](https://github.com/google-deepmind/formal-papers-2022/blob/f1da17ed750fed9c44eb42691a62e7c37c955608/arxiv/2207.08058/Papers/arxiv_2207_08058/FurtherResults.lean) fixes the parameters before quantifying over the error constant. It records a different quantifier order. The quadratic family includes the zero-modulus case, related to the constant-function obstruction of [Matkowski and Wróbel](https://doi.org/10.1016/j.jmaa.2017.02.041). The linear witness gives nonexistence at fixed $m=1$. A constant depending only on dimension must cover even the restricted class used here, with $0\in C$, nonnegative modulus and $\omega(0)=0$. These are sufficient choices for the counterexamples.

**Author:** Lance Skarada  
**Formalization.** [Statement](Challenge.lean) and [Lean proof](Solution.lean). See the [verification notes](README.md) for version details.

---

## 1. Problem Statement

Let $C \subseteq \mathbb{R}^N$ be a convex subset, let $m \in (0, 1]$, and let $\omega : [0, \infty) \to \mathbb{R}$ be a modulus. For the counterexamples we impose the extra restrictions $\omega(t) \ge 0$ for all $t \ge 0$ and $\omega(0) = 0$. Following Lăchescu and Rovența (*Aequationes Math.* 97(3), 2023, `arXiv:2207.08058`, §5), a function $\Phi : C \to \mathbb{R}$ is called **$\delta$-$\omega$-$m$-star-convex** (for $\delta \ge 0$) if
$$\Phi\bigl((1 - \lambda)x + \lambda m y\bigr) \le (1 - \lambda)\Phi(x) + m\lambda\Phi(y) - m\lambda(1 - \lambda)\omega(\|x - y\|_2) + \delta$$
for all $x, y \in C$ and $\lambda \in (0, 1)$; setting $\delta = 0$ recovers **$\omega$-$m$-star-convexity**.

**Problem 1 (`arXiv:2207.08058`, §5):** Does there exist a positive constant $k_N > 0$ depending only on the dimension $N$ such that every $\delta$-$\omega$-$m$-star-convex function $\Phi : C \to \mathbb{R}$ decomposes as $\Phi = \Psi + \Pi$, where $\Psi$ is $\omega$-$m$-star-convex and $\sup_{x \in C} |\Pi(x)| \le k_N \delta$?

**Result:** For every dimension $N \ge 1$, the answer is **no**, established via two independent exact counterexample families.

---

## 2. Counterexample Family 1: The $m \to 1^-$ Constant-Shift Obstruction

Fix any $N \ge 1$, any convex set $C \subseteq \mathbb{R}^N$ with $0 \in C$, any $c \ge 0$, any $\delta > 0$, and any candidate constant $k > 0$. Set $\omega(t) := c t^2$ ($t \ge 0$), choose the integer
$$K := \max\bigl(2, \lfloor k \rfloor + 1\bigr) \ge 2 \quad (K > k), \qquad m := \frac{K - 1}{K} = 1 - \frac{1}{K} \in \left[\tfrac{1}{2}, 1\right),$$
and define $\Phi : \mathbb{R}^N \to \mathbb{R}$ by
$$\Phi(x) := c\|x\|_2^2 + \frac{\delta}{1 - m} = c\|x\|_2^2 + K\delta.$$

### Claim 1.1 ($\Phi$ is $\delta$-$\omega$-$m$-star-convex, and $\Psi_0(x) := c\|x\|_2^2$ is $\omega$-$m$-star-convex)
For any $x, y \in C$ and $\lambda \in (0, 1)$, expanding $\|u\|_2^2 = \langle u, u \rangle$ yields the exact quadratic identity
$$(1 - \lambda)\|x\|_2^2 + m\lambda\|y\|_2^2 - \|(1 - \lambda)x + \lambda m y\|_2^2 - m\lambda(1 - \lambda)\|x - y\|_2^2 = (1 - m)\lambda\Bigl((1 - \lambda)\|x\|_2^2 + m\lambda\|y\|_2^2\Bigr) \ge 0.$$
Setting $\delta = 0$ shows $\Psi_0(x) = c\|x\|_2^2$ is $\omega$-$m$-star-convex (so the approximating class is nonempty). Adding the constant shift $K\delta = \delta/(1 - m)$ gives
$$(1 - \lambda)(K\delta) + m\lambda(K\delta) + \delta - K\delta = -\lambda(1 - m)K\delta + \delta = (1 - \lambda)\delta > 0.$$
Combining the two identities yields
$$(1 - \lambda)\Phi(x) + m\lambda\Phi(y) - m\lambda(1 - \lambda)\omega(\|x - y\|_2) + \delta - \Phi\bigl((1 - \lambda)x + \lambda m y\bigr) = c(1 - m)\lambda\Bigl((1 - \lambda)\|x\|_2^2 + m\lambda\|y\|_2^2\Bigr) + (1 - \lambda)\delta > 0.$$
Hence $\Phi$ is $\delta$-$\omega$-$m$-star-convex on $C$.

### Claim 1.2 (Every $\omega$-$m$-star-convex $\Psi$ satisfies $|\Phi(0) - \Psi(0)| \ge K\delta > k\delta$)
Let $\Psi : \mathbb{R}^N \to \mathbb{R}$ be any $\omega$-$m$-star-convex function on $C$. Since $0 \in C$, evaluating the defining inequality at $x = y = 0$ and $\lambda = 1/2$ gives
$$\Psi(0) \le \frac{1}{2}\Psi(0) + \frac{m}{2}\Psi(0) - \frac{m}{4}\omega(0) = \frac{1 + m}{2}\Psi(0)$$
because $\omega(0) = 0$. Rearranging yields $\frac{1 - m}{2}\Psi(0) \le 0$; since $1 - m = 1/K > 0$, we obtain the sign constraint $\Psi(0) \le 0$. Consequently,
$$|\Phi(0) - \Psi(0)| \ge \Phi(0) - \Psi(0) = K\delta - \Psi(0) \ge K\delta > k\delta.$$
(Moreover, $\Psi = \Psi_0$ achieves $\|\Phi - \Psi_0\|_\infty = \delta/(1 - m)$ exactly, showing that any dimension- and $m$-dependent stability constant for $m \in (0, 1)$ must still diverge at least as $1/(1 - m)$ as $m \to 1^-$.)

---

## 3. Counterexample Family 2: Nonexistence at Fixed $m = 1$ with Linear Modulus $\omega(t) = t$

Fix any $N \ge 1$ and set
$$C := \bigl\{x \in \mathbb{R}^N : \|x\|_2 \le 1\bigr\}, \qquad m := 1, \qquad \omega(t) := t, \qquad \delta := \frac{1}{2}, \qquad \Phi(x) := 0.$$

### Claim 2.1 ($\Phi \equiv 0$ is $(1/2)$-$\omega$-$1$-star-convex on $C$)
For all $x, y \in C$ and $\lambda \in (0, 1)$, we have $\|x - y\|_2 \le \|x\|_2 + \|y\|_2 \le 2$ and $\lambda(1 - \lambda) = \frac{1}{4} - (\lambda - \frac{1}{2})^2 \le \frac{1}{4}$, hence
$$1 \cdot \lambda(1 - \lambda)\|x - y\|_2 \le \frac{1}{4} \cdot 2 = \frac{1}{2} = \delta.$$
Therefore $0 \le (1 - \lambda)\cdot 0 + \lambda \cdot 0 - \lambda(1 - \lambda)\|x - y\|_2 + \frac{1}{2}$.

### Claim 2.2 (No $\omega$-$1$-star-convex function $\Psi : C \to \mathbb{R}$ exists)
The linear obstruction also follows from [Zălinescu, Remark 2.7](https://www.sciencedirect.com/science/article/pii/0022247X83901129/pdf#page=9), which credits Vladimirov, Nesterov and Chekanov for the exact modulus inequality. Restrict a hypothetical exact function to $te_0$ for $|t|\le 1/2$. It is finite and convex on the larger open segment, hence continuous on the restricted interval. Extend it by $+\infty$ off the restricted interval to obtain a proper lower semicontinuous convex function on the real line. Its exact modulus $\mu$ dominates $t$ for $0<t\le1$, and $\mu(1)$ is finite by the endpoint pair. Equation (2.7) gives $\mu(1)\ge n^2\mu(1/n)\ge n$ for every positive integer $n$, a contradiction. This implication uses earlier theory. The Lean argument below uses a discrete telescoping sum.

Suppose for contradiction that $\Psi$ is $\omega$-$1$-star-convex on $C$. Since $N \ge 1$, pick the first standard basis vector $e_0 \in \mathbb{R}^N$ ($\|e_0\|_2 = 1$), and define $\psi : [0, 1] \to \mathbb{R}$ by $\psi(t) := \Psi(t e_0)$. Because $t e_0 \in C$ for all $t \in [0, 1]$, we have
$$\psi\bigl((1 - \lambda)s + \lambda t\bigr) \le (1 - \lambda)\psi(s) + \lambda\psi(t) - \lambda(1 - \lambda)|s - t| \qquad \forall s, t \in [0, 1],\; \lambda \in (0, 1).$$

Fix any positive integer $n \ge 1$, set $h := \frac{1}{4n}$, $x_k := k h \in [0, 1]$ ($0 \le k \le 4n$), and $d_k := \psi(x_k) - \psi(x_{k-1})$ ($1 \le k \le 4n$). For every $1 \le k \le 4n - 1$, applying the inequality at $s = x_{k-1}$, $t = x_{k+1}$, $\lambda = 1/2$ gives
$$\psi(x_k) \le \frac{\psi(x_{k-1}) + \psi(x_{k+1})}{2} - \frac{1}{4}(2h) = \frac{\psi(x_{k-1}) + \psi(x_{k+1})}{2} - \frac{h}{2},$$
so $d_{k+1} - d_k \ge h = \frac{1}{4n} > 0$. In particular, $d_1 < d_2 < \dots < d_{4n}$ is strictly increasing. Grouping into three telescoping blocks:
1. Lower block ($1 \le k \le n$): $\psi(\tfrac{1}{4}) - \psi(0) = \sum_{k=1}^n d_k \le n d_n$, so $d_n \ge \frac{\psi(1/4) - \psi(0)}{n}$.
2. Upper block ($3n + 1 \le k \le 4n$): $\psi(1) - \psi(\tfrac{3}{4}) = \sum_{k=3n+1}^{4n} d_k \ge n d_{3n+1}$, so $d_{3n+1} \le \frac{\psi(1) - \psi(3/4)}{n}$.
3. Middle block ($n \le k \le 3n$, containing $2n + 1$ steps):
   $$d_{3n+1} - d_n = \sum_{k=n}^{3n} (d_{k+1} - d_k) \ge (2n + 1)\frac{1}{4n} = \frac{1}{2} + \frac{1}{4n} > \frac{1}{2}.$$

Combining (1)–(3) yields, for every integer $n \ge 1$,
$$\frac{1}{2} < d_{3n+1} - d_n \le \frac{M}{n}, \qquad M := \psi(1) - \psi\!\left(\tfrac{3}{4}\right) - \psi\!\left(\tfrac{1}{4}\right) + \psi(0).$$
Choosing $n := \max\bigl(1, \lfloor 2|M| \rfloor + 1\bigr)$ gives $n > 2|M|$, so $\frac{M}{n} \le \frac{|M|}{n} < \frac{1}{2}$, a contradiction. Hence no $\omega$-$1$-star-convex function $\Psi$ exists on $C$. $\blacksquare$

---

## 4. Provenance & Related Work

- **Source problem:** G. M. Lăchescu and I. Rovența, *Aequationes Mathematicae* 97(3), pp. 523–535 (2023), `arXiv:2207.08058`, §5, Problem 1.
- **Prior literature:** Counterexample 1 uses the definition of $m$-convexity introduced by Toader. Evaluating at the origin gives $\Psi(0) \le 0$ for $m$-convex / $m$-star-convex functions with $0 \in C$ and $m \in (0, 1)$. Counterexample 2 gives an alternative to the modulus argument above via an elementary discrete $4n$-grid telescoping proof without any regularity hypotheses.
- **Formalization:** All three theorems in [`Challenge.lean`](Challenge.lean) are proved in [`Lachescu2207StarConvex/Proof.lean`](Lachescu2207StarConvex/Proof.lean) (`297` lines) and exported in [`Solution.lean`](Solution.lean) (`42` lines), with non-vacuity and anti-tautology checks in [`Lachescu2207StarConvex/Sanity.lean`](Lachescu2207StarConvex/Sanity.lean) (`75` lines).
