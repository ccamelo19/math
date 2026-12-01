# math

Formally verified mathematics in **Lean 4**.

## Proofs

### OEIS A065129 — Odd continued-fraction periods of $\sqrt{m}$ dividing $m$
- **File:** [`proofs/oeis-a065129.lean`](proofs/oeis-a065129.lean) (self-contained formalization + proof, OEIS [A065129](https://oeis.org/A065129))
- **Conjecture proved:** If the continued-fraction period $L = \mathrm{A003285}(m)$ of $\sqrt{m}$ divides $m$, then $L$ is either even or in $\mathrm{A004613}$ (all prime factors $\equiv 1 \pmod 4$). We also prove the stronger corollary that every odd term $m$ of A065129 belongs to $\mathrm{A004613}$.
- **Verification:** Kernel-checked in Lean 4 with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Proof Idea:** Using the division-free Lagrange recurrence for the simple continued fraction of $\sqrt{m}$, the $(k)$-th convergent satisfies $p_k^2 - m q_k^2 = (-1)^{k+1} Q_{k+1}$. When the period $L$ is odd, $Q_L = 1$ yields a negative Pell solution $p_{L-1}^2 - m q_{L-1}^2 = -1$. Reducing modulo any odd prime $p \mid m$ (and in particular any prime $p \mid L$) shows $-1$ is a square mod $p$, forcing $p \equiv 1 \pmod 4$.

### OEIS A005243 — Infinitely many omissions in Hofstadter's consecutive-sum sequence
- **Statement:** [`statements/oeis-a005243.lean`](statements/oeis-a005243.lean) (from `lefttosolve2/open-math-agents`, OEIS [A005243](https://oeis.org/A005243))
- **Proof:** [`proofs/oeis-a005243.lean`](proofs/oeis-a005243.lean)
- **Theorem:** Starting from $\{1, 2\}$ and repeatedly adjoining all sums of two or more consecutive elements already in the set $S$, there are infinitely many positive integers not in $S$ (originally proved by Quanyu Tang, *Journal of Integer Sequences* 29, 2026).
- **Verification:** Kernel-checked in Lean 4 (`tools/oma.sh check oeis-a005243`) with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Proof size:** `1,275` counted characters (36 lines) vs. `3,371` characters (139 lines) for the upstream proof (**−62.2%**).

#### Proof Idea
Assume for contradiction that all integers $z > K$ belong to $S$. Let $e = K^2 + K + 2$ and $v = 2^e$, and consider $N = 2v^2 \in S$. By definition, $N$ is the sum of elements of $S$ in some interval $[x, y]$ with $x < y < N$:
1. **If $x > K$:** Every integer in $[x, y]$ lies in $S$, so $2N = (y - x + 1)(x + y) = 2^{2e+2}$. Since $y - x + 1 \ge 2$ and $x + y \ge 2$ have opposite parity, one of them is an odd divisor $> 1$ of a power of $2$ — contradiction.
2. **If $x \le K$:** The missing integers in $[0, y] \setminus (S \cap [x, y])$ all lie in $[0, K]$, so
   $$2v^2 \le \frac{y(y+1)}{2} \le 2v^2 + \frac{K(K+1)}{2} < 2v^2 + v.$$
   Comparing $y + 1 \le 2v$ vs. $y \ge 2v$ yields a contradiction in both cases.
