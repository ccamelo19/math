# math

Formally verified mathematics in **Lean 4**.

## Proofs

### Guo & Wang (`arXiv:2501.09626`, Conjecture 4.1) — A $q$-supercongruence modulo $[n]\Phi_n(q)^3$
- **Lean 4 Proof:** [`proofs/guo_wang_2501_09626/`](proofs/guo_wang_2501_09626/) (`QSeries.lean`, `TerminatingIdentities.lean`, `DivisorVanishing.lean`, `ResidueCancellation.lean`, `GuoWangConj1.lean`)
- **Paper:** [`papers/guo_wang_2501_09626_conj1.pdf`](papers/guo_wang_2501_09626_conj1.pdf) ([`.tex`](papers/guo_wang_2501_09626_conj1.tex))
- **Conjecture proved (V. J. W. Guo & C. Wang, *J. Math. Anal. Appl.* 551 (2025), Art. 129673; [arXiv:2501.09626](https://arxiv.org/abs/2501.09626)):** For every positive integer $n \equiv 1 \pmod{4}$,
  $$\sum_{k=0}^{n-1}(-1)^k [6k+1]\frac{(q;q^2)_k^3}{(q^4;q^4)_k^3} q^{3k^2} \equiv \sum_{k=0}^{n-1}(-1)^k [8k+1]\frac{(q;q^4)_k^3}{(q^4;q^4)_k^3} q^{2k^2+k} \pmod{[n]\Phi_n(q)^3}.$$
- **Verification:** Kernel-checked in Lean 4 with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), exporting both the `RatFunc ℚ` congruence (`guo_wang_2501_09626_conj1`) and cleared-denominator `Polynomial ℚ` divisibility (`guo_wang_2501_09626_conj1_poly`).
- **Proof Idea:** Introduce the one-parameter creative-microscoping deformation $L_n(q;a) - R_n(q;a)$ and clear denominators in $x = a + a^{-1}$ to obtain a polynomial $N_n(q;x)$ of degree $\le n - 1$. At any primitive $n$-th root of unity $\zeta$, coalescing terminating basic hypergeometric roots give $\frac{n-1}{2} + 1$ zeros of $W_n(x) = \lim_{q \to \zeta} \frac{N_n(q;x)}{1 - q^n}$, while a terminating quadratic $q$-series evaluation (proved via a 1-line $q$-WZ certificate) forces the cancellation of all residual poles at $a_0 = \zeta^{-4j}$ ($\frac{n+3}{4} \le j \le \frac{n-1}{2}$), giving $\frac{n-1}{2}$ further zeros. Thus $W_n(x) \equiv 0$, yielding $L_n(q;a) \equiv R_n(q;a) \pmod{\Phi_n(q)^2(1-aq^n)(a-q^n)}$; setting $a \to 1$ gives the congruence modulo $\Phi_n(q)^4$, which combines with proper-divisor vanishing via CRT to give the result modulo $[n]\Phi_n(q)^3$.

### OEIS A233332 — Congruence for 4-step composition sums
- **File:** [`proofs/oeis-a233332.lean`](proofs/oeis-a233332.lean) (self-contained formalization + proof, OEIS [A233332](https://oeis.org/A233332))
- **Conjecture proved (L. Edson Jeffery, 2013):** Let $c_n(e) = [x^e] \frac{1-x}{1-2x+x^n}$ be the $(n-1)$-step Fibonacci sequence. For all $n \ge 3$ and $1 \le k \le n - 1$ (in particular $1 \le k \le \lfloor n/2 \rfloor$),
  $$A(n, k) = \sum_{t_0, t_1, t_2, t_3 \in \{1, \dots, n-1\}} c_n(e_0) c_n(e_1) c_n(e_2) c_n(e_3) \equiv n - 2 \pmod{2^{n-3}},$$
  where $e_0 = t_3 - t_0 + k$, $e_1 = t_0 - t_1 + (n - k)$, $e_2 = t_1 - t_2 + k$, $e_3 = t_2 - t_3 + (n - k)$.
- **Verification:** Kernel-checked in Lean 4 with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Proof Idea:** Pair tuples under the 180-degree rotation involution $\sigma(t_0, t_1, t_2, t_3) = (t_2, t_3, t_0, t_1)$, which swaps $(e_0, e_1) \leftrightarrow (e_2, e_3)$ and preserves every summand. Non-fixed points have at most one $e_i \ge n$, so the 2-adic bounds $2^{e-1} \mid c_n(e)$ ($e < n$) and $2^{e-n-1} \mid c_n(e)$ ($n \le e < 2n$) give $2^{n-4} \mid P(t)$, and pairing $\{t, \sigma(t)\}$ yields $2^{n-3} \mid 2 P(t)$. Fixed points ($t_0 = t_2, t_1 = t_3$) contribute $0 \pmod{2^{n-3}}$ except for the $(n - 1 - k) + (k - 1) = n - 2$ boundary pairs with $\{e_0, e_1\} = \{0, n\}$, each contributing $(2^{n-1} - 1)^2 \equiv 1 \pmod{2^{n-3}}$.

### OEIS A196837 — Numerator polynomial coefficients for harmonic-type sums
- **Statement:** [`statements/oeis-a196837.lean`](statements/oeis-a196837.lean) (from `lefttosolve2/open-math-agents`, OEIS [A196837](https://oeis.org/A196837))
- **Proof:** [`proofs/oeis-a196837.lean`](proofs/oeis-a196837.lean)
- **Theorem (Wolfdieter Lang, 2011):** For $n \ge 1$ and $0 \le m < n$, the coefficient $T(n, m) = [x^m] \sum_{j=1}^n \prod_{k \ne j} (1 - k x)$ equals $(n - m) \, s_1(n + 1, n + 1 - m)$, where $s_1$ are the signed Stirling numbers of the first kind.
- **Verification:** Kernel-checked in Lean 4 with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Proof Idea:** Let $Q_n(x) = \prod_{k=1}^n (1 - k x)$ and $R_n(x) = \prod_{j=0}^n (x - j)$. By the product rule, $P_n(x) = n Q_n(x) - x Q_n'(x)$, so $[x^m] P_n(x) = (n - m) [x^m] Q_n(x)$. Induction on $n$ shows $[x^m] Q_n(x) = [x^{n+1-m}] R_n(x) = s_1(n + 1, n + 1 - m)$.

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
