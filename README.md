# math-proofs

Machine-checked proofs and counterexamples in pure-kernel **Lean 4**, curated by **Lance Skarada**.

Every entry in `results/` is self-contained: a short, human-auditable `Challenge.lean` statement file (holding only the intentional specification holes), a complete proof (`Solution.lean` and its library modules) with **zero `sorry`** and **zero `native_decide` / `bv_decide`**, a readable `PROOF.md` writeup, and a `comparator.json` manifest audited locally across **5 distinct Lean 4 kernel implementations in 6 checks** (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Results

| Problem | Status | Summary | Spec | Writeup | Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [**Lyons ICM 2014 §2.5 Determinantal Mixtures of Projection DPPs**](results/lyons_1406_dpp_mixture_sr/) | **Fully resolved (Parts 1 & 2, finite & countable)** | Resolves both questions of Lyons ICM 2014 §2.5 (`arXiv:1406.2707`, p. 8): (Part 1) explicit rational `Fin 4` and complete `HilbertBasis` on $\ell^2(\mathbb{N})$ counterexamples proving $\mathbb{E}_{I \sim P^D}[P^{H_I}]$ need not be determinantal for any complex kernel $Q$ (Hermitian or not); (Part 2) proves every determinantal (or arbitrary Strongly Rayleigh) mixture over finite or countable $E, \iota$ exists on $2^E$, has Strongly Rayleigh finite-window marginals satisfying Brändén's differential inequality, and has disjoint negative correlations. | [`Challenge.lean`](results/lyons_1406_dpp_mixture_sr/Challenge.lean) *(204 lines)* | [`PROOF.md`](results/lyons_1406_dpp_mixture_sr/PROOF.md) | 5 distinct Lean 4 kernels / 6 checks (`v4.36.0`) |
| [**COLT 2025 Data Selection for Mean Estimation**](results/colt25-mean-selection/) | **Resolved for $d \le 3$, $n \in \{2,3\}$, $d \ge 400 n^4$ + $d \ge 4$ breakdown** | Resolves COLT 2025 Question 1 across four regimes: sharp dimensional phase transition $F(d,n) = \frac{2n}{2n-1} \iff d \le 3$ ($\forall n \ge 2$), complete $n = 2$ and $n = 3$ columns including irrational constants $F(4,3) = \frac{47-\sqrt{13}}{36}$ and $F(5,3) = \frac{61-2\sqrt{10}}{45}$, and universal large-$d$ regular-simplex law $F(d,n) = 1 + \frac{d+1-n}{dn}$ ($d \ge 400 n^4$). | [`MathStudio/Specs/`](results/colt25-mean-selection/MathStudio/Specs/) *(4 specs, 266 lines)* | [`PROOF.md`](results/colt25-mean-selection/PROOF.md) | 5 distinct Lean 4 kernels / 6 checks (`v4.36.0`) |
| [**Recht–Ré Noncommutative AM-GM**](results/recht-re-amgm/) | **Resolved for $m \le 5$ + $m=6$ witnesses** | Proves $m=4$ for all $n \ge 4$ ($\mathbb{R},\mathbb{C}$), exact two-sided $n^*(5)=6$, upper bound for all $n \ge 5$, first upper-side failure at $(6,6)$, and lower-side failure at $(7,6)$ ($n^*(6) \ge 8$). | [`Challenge.lean`](results/recht-re-amgm/Challenge.lean) *(79 lines)* | [`PROOF.md`](results/recht-re-amgm/PROOF.md) | 5 distinct Lean 4 kernels / 6 checks (`v4.36.0`) |
| [**3-Qubit Stabilizer Purity Threshold**](results/stab3-purity-threshold/) | **Proved & sharp** | Proves Open Quantum Problem E29 (Conjecture 1 for $n=3$ of Liu et al., *PRX Quantum* 2026): every 3-qubit state $\rho$ with $\operatorname{Tr}(\rho^2) \le \frac{2}{15}$ lies in $\mathrm{STAB}_3$, and $\frac{2}{15}$ is tight. | [`Challenge.lean`](results/stab3-purity-threshold/Challenge.lean) *(63 lines)* | [`PROOF.md`](results/stab3-purity-threshold/PROOF.md) | 5 distinct Lean 4 kernels / 6 checks (`v4.36.0`) |

## Approach & AI Transparency

These results are developed with an AI-assisted mathematical workflow (SDP/PyTorch exploration, exact rational SymPy certificate extraction, and Lean 4 proof engineering guided by Lance Skarada). No unverified claim is kept: every theorem listed above is checked from its standalone `Challenge.lean` specification across 5 distinct Lean 4 kernel implementations in 6 local checks without compiler-trust shortcuts.

## License

[MIT](LICENSE) — Copyright (c) 2026 Lance Skarada.
