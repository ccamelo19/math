import Mathlib

/-!
# OEIS A196837: Triangle of numerator polynomial coefficients for harmonic-number-type sums

Source: https://oeis.org/A196837
Credit: Wolfdieter Lang (2011)

The n-th row of triangle A196837 consists of the coefficients of the numerator polynomial
`P_n(x) = sum_{j=1}^n prod_{k != j, 1 <= k <= n} (1 - k * x)` of
`sum_{k=1}^n 1 / (1 - k * x) = P_n(x) / prod_{k=1}^n (1 - k * x)`.
Wolfdieter Lang (2011) states that for `n >= 1` and `0 <= m < n`,
`T(n, m) = (n - m) * S1(n + 1, n + 1 - m)`, where `S1` denotes the signed Stirling
numbers of the first kind (`[x^k] prod_{j=0}^{n-1} (x - j)`).

## Proof Idea
Let $Q_n(x) = \prod_{k=1}^n (1 - k x)$ and $R_n(x) = \prod_{j=0}^n (x - j)$.
1. By the product rule, $Q_n'(x) = \sum_{j=1}^n (-j) \prod_{k \ne j} (1 - k x)$, so
   $$n Q_n(x) - x Q_n'(x) = \sum_{j=1}^n ((1 - jx) + jx) \prod_{k \ne j} (1 - kx) = P_n(x).$$
   Extracting $[x^m]$ gives $T(n, m) = (n - m) [x^m] Q_n(x)$.
2. Since $Q_n(x)$ is the reciprocal polynomial of $R_n(x) / x$ (proved by induction on $n$),
   $[x^m] Q_n(x) = [x^{n + 1 - m}] R_n(x) = s_1(n + 1, n + 1 - m)$ for all $0 \le m \le n$.
-/

namespace OMA.S_oeis_a196837

open Polynomial

/-- Numerator polynomial `P_n(x) = ∑_{j=1}^n ∏_{k ≠ j} (1 - k x)`. -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.Icc 1 n, ∏ k ∈ (Finset.Icc 1 n).erase j, (1 - (k : ℤ) • X)

/-- Coefficient `T(n, m) = [x^m] P_n(x)`. -/
noncomputable def T (n m : ℕ) : ℤ :=
  (P n).coeff m

/-- Signed Stirling numbers of the first kind `[x^k] ∏_{j=0}^{n-1} (x - j)`. -/
noncomputable def s1 (n k : ℕ) : ℤ :=
  (∏ j ∈ Finset.range n, (X - C (j : ℤ))).coeff k

private noncomputable def Q (n : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X)

private noncomputable def R (n : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range (n + 1), (X - C (j : ℤ))

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ[X]) :
    (∏ k ∈ s, f k).derivative = ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * (f j).derivative := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, mul_comm (f a).derivative]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : a ≠ j := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

private lemma P_eq_Q (n : ℕ) : P n = (n : ℤ) • Q n - X * (Q n).derivative := by
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hQ : (n : ℤ) • Q n =
      ∑ j ∈ Finset.Icc 1 n, (∏ k ∈ (Finset.Icc 1 n).erase j, (1 - (k : ℤ) • X)) *
        (1 - (j : ℤ) • X) := by
    calc (n : ℤ) • Q n
        = (Finset.Icc 1 n).card • Q n := by rw [hcard, natCast_zsmul]
      _ = ∑ _j ∈ Finset.Icc 1 n, Q n := (Finset.sum_const _).symm
      _ = _ := Finset.sum_congr rfl fun j hj => by rw [Q, Finset.prod_erase_mul _ _ hj]
  have hd : X * (Q n).derivative =
      ∑ j ∈ Finset.Icc 1 n, (∏ k ∈ (Finset.Icc 1 n).erase j, (1 - (k : ℤ) • X)) *
        (-((j : ℤ) • X)) := by
    rw [Q, derivative_finset_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hderiv : (1 - (j : ℤ) • X : ℤ[X]).derivative = -C (j : ℤ) := by
      rw [smul_eq_C_mul]
      simp
    rw [hderiv, smul_eq_C_mul]
    ring
  rw [hQ, hd, ← Finset.sum_sub_distrib, P]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma coeff_P (n m : ℕ) : (P n).coeff m = ((n : ℤ) - m) * (Q n).coeff m := by
  rw [P_eq_Q, coeff_sub, smul_eq_C_mul, coeff_C_mul]
  cases m with
  | zero => simp
  | succ r =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

private lemma Q_succ (n : ℕ) : Q (n + 1) = Q n * (1 - ((n + 1 : ℕ) : ℤ) • X) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [Q, Q, hIcc, Finset.prod_insert hnotmem, mul_comm]

private lemma R_succ (n : ℕ) : R (n + 1) = R n * (X - C ((n + 1 : ℕ) : ℤ)) := by
  rw [R, R, Finset.prod_range_succ]

private lemma natDegree_Q_le (n : ℕ) : (Q n).natDegree ≤ n := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [Q_succ]
    refine le_trans natDegree_mul_le ?_
    have h1 : (1 - ((n + 1 : ℕ) : ℤ) • X : ℤ[X]).natDegree ≤ 1 := by
      rw [smul_eq_C_mul]
      exact le_trans (natDegree_sub_le _ _) (max_le (by simp)
        (le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])))
    omega

private lemma natDegree_R_le (n : ℕ) : (R n).natDegree ≤ n + 1 := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [R_succ]
    refine le_trans natDegree_mul_le ?_
    have h1 : (X - C ((n + 1 : ℕ) : ℤ) : ℤ[X]).natDegree ≤ 1 :=
      le_trans (natDegree_sub_le _ _) (max_le (by rw [natDegree_X]) (by rw [natDegree_C]; omega))
    omega

private lemma coeff_R_zero (n : ℕ) : (R n).coeff 0 = 0 := by
  rw [R, Finset.prod_range_succ']
  simp

private lemma coeff_Q_eq_coeff_R : ∀ (n m : ℕ), m ≤ n → (Q n).coeff m = (R n).coeff (n + 1 - m) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    simp [Q, R]
  | succ n ih =>
    intro m hm
    rw [Q_succ, R_succ]
    have hQmul : ∀ k, (Q n * (1 - ((n + 1 : ℕ) : ℤ) • X)).coeff k =
        (Q n).coeff k - (if k = 0 then 0 else ((n + 1 : ℕ) : ℤ) * (Q n).coeff (k - 1)) := by
      intro k
      rw [smul_eq_C_mul, mul_sub, mul_one, coeff_sub, ← mul_assoc, mul_comm (Q n) (C _),
        mul_assoc, coeff_C_mul]
      cases k with
      | zero => simp
      | succ r => simp
    have hRmul : ∀ k, (R n * (X - C ((n + 1 : ℕ) : ℤ))).coeff k =
        (if k = 0 then 0 else (R n).coeff (k - 1)) - ((n + 1 : ℕ) : ℤ) * (R n).coeff k := by
      intro k
      rw [mul_sub, coeff_sub, coeff_mul_C]
      cases k with
      | zero => simp [mul_comm]
      | succ r => simp [mul_comm]
    rw [hQmul, hRmul]
    cases m with
    | zero =>
      have hne : n + 1 + 1 - 0 ≠ 0 := by omega
      have hsub : n + 1 + 1 - 0 - 1 = n + 1 := by omega
      have hgt : (R n).natDegree < n + 1 + 1 - 0 := by
        have := natDegree_R_le n; omega
      simp only [↓reduceIte, hne, hsub, sub_zero, coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      exact ih 0 (Nat.zero_le n)
    | succ r =>
      have hsub0 : n + 1 + 1 - (r + 1) = n + 1 - r := by omega
      rw [hsub0]
      have hne1 : r + 1 ≠ 0 := by omega
      have hne2 : n + 1 - r ≠ 0 := by omega
      have hsub1 : r + 1 - 1 = r := by omega
      have hsub2 : n + 1 - r - 1 = n - r := by omega
      simp only [hne1, hne2, ↓reduceIte, hsub1, hsub2]
      rw [ih r (by omega)]
      by_cases hr : r = n
      · subst hr
        have hgt : (Q r).natDegree < r + 1 := by
          have := natDegree_Q_le r; omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, Nat.sub_self, coeff_R_zero]
      · have hsub4 : n - r = n + 1 - (r + 1) := by omega
        rw [hsub4, ih (r + 1) (by omega)]

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m < n →
    T n m = ((n : ℤ) - (m : ℤ)) * s1 (n + 1) (n + 1 - m) := by
  intro n _ m hm
  rw [T, coeff_P, s1, ← R, coeff_Q_eq_coeff_R n m (by omega)]

end OMA.S_oeis_a196837
