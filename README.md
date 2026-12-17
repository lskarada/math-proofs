# math-proofs

Machine-checked proofs and counterexamples in pure-kernel **Lean 4**, curated by **Lance Skarada**.

Every entry in `results/` is self-contained: a short, human-auditable `Challenge.lean` statement file (holding only the intentional specification holes), a complete proof (`Solution.lean` and its library modules) with **zero `sorry`** and **zero `native_decide` / `bv_decide`**, a readable `PROOF.md` writeup, and a `comparator.json` manifest audited locally across **5 distinct Lean 4 kernel implementations in 6 checks** (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`) using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Results

| Problem | Status | Summary | Spec | Writeup | Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [**Recht–Ré Noncommutative AM-GM**](results/recht-re-amgm/) | **Resolved for $m \le 5$ + $m=6$ witnesses** | Proves $m=4$ for all $n \ge 4$ ($\mathbb{R},\mathbb{C}$), exact two-sided $n^*(5)=6$, upper bound for all $n \ge 5$, first upper-side failure at $(6,6)$, and lower-side failure at $(7,6)$ ($n^*(6) \ge 8$). | [`Challenge.lean`](results/recht-re-amgm/Challenge.lean) *(79 lines)* | [`PROOF.md`](results/recht-re-amgm/PROOF.md) | 5 distinct Lean 4 kernels / 6 checks (`v4.36.0`) |
| [**3-Qubit Stabilizer Purity Threshold**](results/stab3-purity-threshold/) | **Proved & sharp** | Proves Open Quantum Problem E29 (Conjecture 1 for $n=3$ of Liu et al., *PRX Quantum* 2026): every 3-qubit state $\rho$ with $\operatorname{Tr}(\rho^2) \le \frac{2}{15}$ lies in $\mathrm{STAB}_3$, and $\frac{2}{15}$ is tight. | [`Challenge.lean`](results/stab3-purity-threshold/Challenge.lean) *(63 lines)* | [`PROOF.md`](results/stab3-purity-threshold/PROOF.md) | 5 distinct Lean 4 kernels / 6 checks (`v4.36.0`) |

## Approach & AI Transparency

These results are developed with an AI-assisted mathematical workflow (SDP/PyTorch exploration, exact rational SymPy certificate extraction, and Lean 4 proof engineering guided by Lance Skarada). No unverified claim is kept: every theorem listed above is checked from its standalone `Challenge.lean` specification across 5 distinct Lean 4 kernel implementations in 6 local checks without compiler-trust shortcuts.

## License

[MIT](LICENSE) — Copyright (c) 2026 Lance Skarada.
