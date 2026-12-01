/-
Main assembly of **Conjecture 1 of V. J. W. Guo and C. Wang (arXiv:2501.09626, Jan 2025)**:

For every positive integer `n ≡ 1 (mod 4)`,
  `∑_{k=0}^{n-1} (-1)^k [6k+1] (q; q^2)_k^3 / (q^4; q^4)_k^3 * q^{3k^2}`
  `≡ ∑_{k=0}^{n-1} (-1)^k [8k+1] (q; q^4)_k^3 / (q^4; q^4)_k^3 * q^{2k^2+k}  (mod [n] Φ_n(q)^3)`.

We export both:
1. `guo_wang_2501_09626_conj1`: the `RatFunc ℚ` congruence statement
     `ratCongrZero (qInt X n * cyclotomic n ℚ ^ 3) (L_rat n - R_rat n)`.
2. `guo_wang_2501_09626_conj1_poly`: the equivalent cleared-denominator `Polynomial ℚ`
     divisibility statement
     `qInt X n * cyclotomic n ℚ ^ 3 ∣ (N_poly n).eval 2`.
-/

import GuoWang.ResidueCancellation

open Polynomial Finset
open scoped BigOperators

namespace GuoWang

section FinalAssembly

/-- **Vanishing of `derivQAt ζ (N_poly n)` (Proposition 3.3 / Lemma 3.2 combined):**
For `n > 1` with `n ≡ 1 (mod 4)`, the `q`-derivative of `N_poly n` at `ζ = e^{2πi/n}`
vanishes identically in `Polynomial ℂ`. -/
theorem derivQAt_N_poly_eq_zero {n : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1) :
    derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) (N_poly n) = 0 := by
  have hn0 : 0 < n := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζn : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ n = 1 := hprim.pow_eq_one
  have hζ_ne : Complex.exp (2 * Real.pi * Complex.I / n) ≠ 0 := hprim.ne_zero hn0.ne'
  have hN0 : evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) (N_poly n) = 0 :=
    evalAtQ_N_poly_eq_zero hn1 hn4
  -- Factor `N_poly n = C (cyclotomic n ℚ) * G` where `G.natDegree ≤ n - 1`:
  have hdvd_coeff : ∀ i : ℕ, cyclotomic n ℚ ∣ (N_poly n).coeff i :=
    fun i => cyclotomic_dvd_coeff_of_evalAtQ_zero hn0 (N_poly n) hN0 i
  choose g hg using hdvd_coeff
  set G : Polynomial (Polynomial ℚ) := ∑ i ∈ range n, C (g i) * X ^ i
  have hNG : N_poly n = C (cyclotomic n ℚ) * G := by
    apply Polynomial.ext
    intro i
    rw [coeff_C_mul]
    have hGi : G.coeff i = if i < n then g i else 0 := by
      simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (range n) i]
      simp only [mem_range]
    rw [hGi]
    by_cases hi : i < n
    · rw [if_pos hi]; exact hg i
    · rw [if_neg hi, mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_N_poly_le n) (by omega))
  -- Compute `derivQAt ζ (N_poly n) = C (aeval ζ (derivative (cyclotomic n ℚ))) * evalAtQ ζ G`:
  have hPhi0 : aeval (Complex.exp (2 * Real.pi * Complex.I / n)) (cyclotomic n ℚ) = 0 := by
    have hmap : aeval (Complex.exp (2 * Real.pi * Complex.I / n)) (cyclotomic n ℚ) =
        eval (Complex.exp (2 * Real.pi * Complex.I / n)) (cyclotomic n ℂ) := by
      rw [aeval_def, ← map_cyclotomic n (algebraMap ℚ ℂ), eval_map]
    rw [hmap, ← IsRoot.def]
    exact hprim.isRoot_cyclotomic hn0
  have hderiv_fac : derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) (N_poly n) =
      C (aeval (Complex.exp (2 * Real.pi * Complex.I / n)) (derivative (cyclotomic n ℚ))) *
        evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) G := by
    rw [hNG, derivQAt_mul, derivQAt_C, evalAtQ_C, hPhi0, map_zero, zero_mul, add_zero]
  -- Since `cyclotomic n ℚ ≠ 0` in `RatFunc ℚ`, `G` also vanishes at `q^(4*m+1) + q^(-(4*m+1))`:
  have hG_term : ∀ m : ℕ, m ≤ (n - 1) / 2 →
      G.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ))
        ((RatFunc.X : RatFunc ℚ) ^ (4 * m + 1) + ((RatFunc.X : RatFunc ℚ) ^ (4 * m + 1))⁻¹) = 0 := by
    intro m hm
    have hN_term := eval₂_N_poly_terminating hn1 hn4 hm
    rw [hNG, eval₂_mul, eval₂_C] at hN_term
    have hPhi_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) (cyclotomic n ℚ) ≠ 0 := by
      intro hz
      have := RatFunc.algebraMap_injective ℚ (by simpa [map_zero] using hz)
      exact Polynomial.cyclotomic_ne_zero n ℚ this
    exact (mul_eq_zero.mp hN_term).resolve_left hPhi_ne
  -- Apply `eq_zero_of_root_count` to `derivQAt ζ (N_poly n)`!
  refine eq_zero_of_root_count hn1 hn_odd
    (derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) (N_poly n)) ?_ ?_ ?_
  · exact le_trans (natDegree_derivQAt_le _ (N_poly n)) (natDegree_N_poly_le n)
  · -- Root at `x = 2` from `m = c = (n - 1) / 4`:
    set c : ℕ := (n - 1) / 4
    have hc_le : c ≤ (n - 1) / 2 := by omega
    have h4c1 : 4 * c + 1 = n := by omega
    have hx2 : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * c + 1) +
        ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * c + 1))⁻¹ = 2 := by
      rw [h4c1, hζn, inv_one]; norm_num
    rw [hderiv_fac]
    exact dvd_mul_of_dvd_right (single_root_dvd hn0 G (hG_term c hc_le) hx2) _
  · -- Double roots at `x_j = ζ^(4*j) + (ζ^(4*j))⁻¹` for `1 ≤ j ≤ (n - 1) / 2`:
    intro j hj
    rw [Finset.mem_Icc] at hj
    set c : ℕ := (n - 1) / 4
    by_cases hjc : j ≤ c
    · -- `1 ≤ j ≤ c`: coalescing roots at `m₁ = c - j` and `m₂ = c + j` of `G`!
      have hm1 : c - j ≤ (n - 1) / 2 := by omega
      have hm2 : c + j ≤ (n - 1) / 2 := by omega
      have hab : 4 * (c - j) + 1 ≠ 4 * (c + j) + 1 := by omega
      have hx1 : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * (c - j) + 1) +
          ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * (c - j) + 1))⁻¹ =
          (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j) +
            ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j))⁻¹ := by
        generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hζn hζ_ne ⊢
        have hpow : ζ ^ (4 * (c - j) + 1) = (ζ ^ (4 * j))⁻¹ := by
          apply mul_right_cancel₀ (pow_ne_zero (4 * j) hζ_ne)
          rw [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), ← pow_add,
            show 4 * (c - j) + 1 + 4 * j = n by omega, hζn]
        rw [hpow, inv_inv, add_comm]
      have hx2 : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * (c + j) + 1) +
          ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * (c + j) + 1))⁻¹ =
          (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j) +
            ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j))⁻¹ := by
        generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hζn ⊢
        have hpow : ζ ^ (4 * (c + j) + 1) = ζ ^ (4 * j) := by
          rw [show 4 * (c + j) + 1 = n + 4 * j by omega, pow_add, hζn, one_mul]
        rw [hpow]
      rw [hderiv_fac]
      exact dvd_mul_of_dvd_right
        (coalescing_roots_sq_dvd hn0 hab G (hG_term (c - j) hm1) (hG_term (c + j) hm2) hx1 hx2) _
    · -- `c + 1 ≤ j ≤ (n - 1) / 2`: pole cancellation from `X_sub_C_sq_dvd_derivQAt_N_poly`!
      exact X_sub_C_sq_dvd_derivQAt_N_poly hn1 hn4 (by omega) hj.2

/-- **Divisibility by `Φ_n(q)^4` at `x = 2`:**
For `n > 1` with `n ≡ 1 (mod 4)`, `(cyclotomic n ℚ)^4 ∣ (N_poly n).eval 2`. -/
theorem cyclotomic_pow_four_dvd_eval_two_N_poly {n : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1) :
    (cyclotomic n ℚ) ^ 4 ∣ (N_poly n).eval 2 := by
  have hn0 : 0 < n := by omega
  have hN0 := evalAtQ_N_poly_eq_zero hn1 hn4
  have hN1 := derivQAt_N_poly_eq_zero hn1 hn4
  -- Factor `N_poly n = C ((cyclotomic n ℚ)^2) * M_poly` with `M_poly.natDegree ≤ n - 1`:
  have hdvd2 : ∀ i : ℕ, (cyclotomic n ℚ) ^ 2 ∣ (N_poly n).coeff i :=
    fun i => cyclotomic_sq_dvd_coeff_of_derivQAt_zero hn0 (N_poly n) hN0 hN1 i
  choose m hm using hdvd2
  set M_poly : Polynomial (Polynomial ℚ) := ∑ i ∈ range n, C (m i) * X ^ i
  have hNM : N_poly n = C ((cyclotomic n ℚ) ^ 2) * M_poly := by
    apply Polynomial.ext
    intro i
    rw [coeff_C_mul]
    have hMi : M_poly.coeff i = if i < n then m i else 0 := by
      simp only [M_poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (range n) i]
      simp only [mem_range]
    rw [hMi]
    by_cases hi : i < n
    · rw [if_pos hi]; exact hm i
    · rw [if_neg hi, mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_N_poly_le n) (by omega))
  -- From `eval₂_N_poly_terminating` at `m = (n - 1) / 4`, `M_poly` vanishes at `q^n + q^(-n)`:
  set q : RatFunc ℚ := RatFunc.X
  have hq_ne : q ≠ 0 := RatFunc.X_ne_zero
  have hM_qn : M_poly.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (q ^ n + (q ^ n)⁻¹) = 0 := by
    have hN_qn := eval₂_N_poly_terminating hn1 hn4 (m := (n - 1) / 4) (by omega)
    rw [show 4 * ((n - 1) / 4) + 1 = n by omega] at hN_qn
    rw [hNM, eval₂_mul, eval₂_C] at hN_qn
    have hPhi2_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) ((cyclotomic n ℚ) ^ 2) ≠ 0 := by
      intro hz
      have := RatFunc.algebraMap_injective ℚ (by simpa [map_zero] using hz)
      exact Polynomial.cyclotomic_ne_zero n ℚ this
    exact (mul_eq_zero.mp hN_qn).resolve_left hPhi2_ne
  -- Clear `q^(n*(n-1))` to get a polynomial identity in `Polynomial ℚ`:
  have hsum_zero :
      ∑ i ∈ range n, m i * (X : Polynomial ℚ) ^ (n * (n - 1 - i)) * (X ^ (2 * n) + 1) ^ i = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_zero, map_sum]
    have h0 : q ^ (n * (n - 1)) *
        M_poly.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (q ^ n + (q ^ n)⁻¹) = 0 := by
      rw [hM_qn, mul_zero]
    rw [← h0]
    simp only [M_poly, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < n := mem_range.mp hi
    simp only [map_mul, map_add, map_pow, map_one, RatFunc.algebraMap_X]
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) (m i) * q ^ (n * (n - 1 - i)) * (q ^ (2 * n) + 1) ^ i =
      q ^ (n * (n - 1)) * (algebraMap (Polynomial ℚ) (RatFunc ℚ) (m i) * (q ^ n + (q ^ n)⁻¹) ^ i)
    have hqni : q ^ (n * (n - 1)) = q ^ (n * (n - 1 - i)) * (q ^ n) ^ i := by
      rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hmul_q : q ^ n * (q ^ n + (q ^ n)⁻¹) = q ^ (2 * n) + 1 := by
      rw [mul_add, mul_inv_cancel₀ (pow_ne_zero n hq_ne), ← pow_add, show n + n = 2 * n by omega]
    rw [hqni, ← hmul_q, mul_pow]
    ring
  -- Express `X^(n*(n-1)) * M_poly.eval 2` as a sum and subtract `hsum_zero`:
  have heval2_eq : (X : Polynomial ℚ) ^ (n * (n - 1)) * M_poly.eval 2 =
      ∑ i ∈ range n, m i * (X : Polynomial ℚ) ^ (n * (n - 1 - i)) *
        ((2 * X ^ n) ^ i - (X ^ (2 * n) + 1) ^ i) := by
    have h1 : (X : Polynomial ℚ) ^ (n * (n - 1)) * M_poly.eval 2 =
        ∑ i ∈ range n, m i * (X : Polynomial ℚ) ^ (n * (n - 1 - i)) * (2 * X ^ n) ^ i := by
      simp only [M_poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < n := mem_range.mp hi
      have hpow : (X : Polynomial ℚ) ^ (n * (n - 1)) = X ^ (n * (n - 1 - i)) * (X ^ n) ^ i := by
        rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      rw [hpow, mul_pow]; ring
    rw [h1, ← sub_zero (∑ i ∈ range n, _), ← hsum_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- Every summand is divisible by `2*X^n - (X^(2*n) + 1) = -(X^n - 1)^2`, hence by `(cyclotomic n ℚ)^2`:
  have hPhi2_dvd_prod : (cyclotomic n ℚ) ^ 2 ∣ (X : Polynomial ℚ) ^ (n * (n - 1)) * M_poly.eval 2 := by
    rw [heval2_eq]
    refine Finset.dvd_sum fun i _ => ?_
    refine dvd_mul_of_dvd_right ?_ _
    have hsub : (2 * (X : Polynomial ℚ) ^ n - (X ^ (2 * n) + 1)) ∣
        ((2 * X ^ n) ^ i - (X ^ (2 * n) + 1) ^ i) := sub_dvd_pow_sub_pow _ _ i
    refine dvd_trans ?_ hsub
    have hsq : (2 * (X : Polynomial ℚ) ^ n - (X ^ (2 * n) + 1)) = -((X ^ n - 1) ^ 2) := by
      rw [show 2 * n = n + n by omega, pow_add]; ring
    rw [hsq, dvd_neg]
    exact pow_dvd_pow_of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ) 2
  -- Cancel `X^(n*(n-1))` since `IsCoprime X (cyclotomic n ℚ)`:
  have hcop_X : IsCoprime (X : Polynomial ℚ) (cyclotomic n ℚ) := by
    rcases Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ with ⟨r, hr⟩
    refine ⟨X ^ (n - 1), -r, ?_⟩
    have h1 : (X : Polynomial ℚ) ^ (n - 1) * X = X ^ n := by
      rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hn0]
    rw [h1]
    calc (X : Polynomial ℚ) ^ n + -r * cyclotomic n ℚ
        = X ^ n - cyclotomic n ℚ * r := by ring
      _ = X ^ n - (X ^ n - 1) := by rw [← hr]
      _ = 1 := by ring
  have hcop_pow : IsCoprime ((X : Polynomial ℚ) ^ (n * (n - 1))) ((cyclotomic n ℚ) ^ 2) :=
    (hcop_X.pow_left).pow_right
  have hPhi2_dvd_M : (cyclotomic n ℚ) ^ 2 ∣ M_poly.eval 2 :=
    hcop_pow.symm.dvd_of_dvd_mul_left hPhi2_dvd_prod
  -- Conclude `(cyclotomic n ℚ)^4 ∣ (N_poly n).eval 2`:
  rw [hNM, eval_mul, eval_C, show (cyclotomic n ℚ) ^ 4 = (cyclotomic n ℚ) ^ 2 * (cyclotomic n ℚ) ^ 2 by ring]
  exact mul_dvd_mul_left _ hPhi2_dvd_M

/-- **Main Theorem (Conjecture 1 of Guo & Wang, `arXiv:2501.09626`, `RatFunc ℚ` form):**
For every positive integer `n ≡ 1 (mod 4)`,
`L_rat n - R_rat n ≡ 0 (mod [n]_q Φ_n(q)^3)` in `ℚ(q)`. -/
theorem guo_wang_2501_09626_conj1 {n : ℕ} (hn : 0 < n) (hn4 : n % 4 = 1) :
    ratCongrZero (qInt (X : Polynomial ℚ) n * cyclotomic n ℚ ^ 3) (L_rat n - R_rat n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hLR : L_rat 1 - R_rat 1 = 0 := by
      unfold L_rat R_rat
      simp [qPoch_zero, qInt]
    rw [hLR]
    exact ratCongrZero_zero _
  · have hn_gt : 1 < n := by omega
    have hcop4 : Nat.Coprime 4 n := by
      have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
    -- 1. Congruence modulo `Φ_n(q)^4`:
    have h4 : ratCongrZero (cyclotomic n ℚ ^ 4) (L_rat n - R_rat n) := by
      have hev := eval_two_N_poly_ratFunc hn
      set D : Polynomial ℚ := qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (n - 1) ^ 3
      have hD_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) D =
          (qPoch (RatFunc.X ^ 4 : RatFunc ℚ) (RatFunc.X ^ 4) (n - 1)) ^ 3 := by
        simp only [D, map_pow, qPoch_map, RatFunc.algebraMap_X]
      have hD_cop : IsCoprime D (cyclotomic n ℚ ^ 4) := by
        have hbase : IsCoprime (qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (n - 1)) (cyclotomic n ℚ) :=
          qPoch_X4_isCoprime_cyclotomic hn hcop4 (by omega)
        exact (hbase.pow_left).pow_right
      have hD_ne_poly : D ≠ 0 := by
        refine pow_ne_zero 3 ?_
        unfold qPoch
        refine Finset.prod_ne_zero_iff.mpr fun j _ hz => ?_
        have h0 := congr_arg (Polynomial.eval 0) hz
        simp [zero_pow (by omega : 4 ≠ 0)] at h0
      have hD_ne_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) D ≠ 0 := by
        intro hz
        exact hD_ne_poly (RatFunc.algebraMap_injective ℚ (by simpa [map_zero] using hz))
      refine ⟨(N_poly n).eval 2, D, hD_ne_poly, hD_cop,
        cyclotomic_pow_four_dvd_eval_two_N_poly hn_gt hn4, ?_⟩
      rw [eq_div_iff hD_ne_rf, mul_comm, hD_map]
      exact hev.symm
    -- 2. Congruence modulo `Φ_d(q)` for all proper divisors `1 < d < n` of `n`:
    have hd : ∀ d ∈ n.divisors, 1 < d → d < n → ratCongrZero (cyclotomic d ℚ) (L_rat n - R_rat n) := by
      intro d hd_mem hd1 _
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
      have hd_odd : d % 2 = 1 := by
        by_contra h
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := dvd_trans h2d hdvd
        omega
      exact ratCongrZero_sub
        (L_rat_congr_zero_mod_cyclotomic hd1 hd_odd hdvd)
        (R_rat_congr_zero_mod_cyclotomic hd1 hd_odd hdvd)
    -- 3. Assemble via CRT (`ratCongrZero_qInt_mul_cyclotomic_cube`):
    exact ratCongrZero_qInt_mul_cyclotomic_cube hn_gt h4 hd

/-- **Main Theorem (Cleared-denominator `Polynomial ℚ` form):**
For every positive integer `n ≡ 1 (mod 4)`,
`[n]_q * Φ_n(q)^3 ∣ (N_poly n).eval 2` in `ℚ[q]`, where
`(N_poly n).eval 2 = (q^4; q^4)_{n-1}^3 * (L_rat n - R_rat n)`. -/
theorem guo_wang_2501_09626_conj1_poly {n : ℕ} (hn : 0 < n) (hn4 : n % 4 = 1) :
    qInt (X : Polynomial ℚ) n * cyclotomic n ℚ ^ 3 ∣ (N_poly n).eval 2 := by
  rcases guo_wang_2501_09626_conj1 hn hn4 with ⟨num, den, hden_ne_poly, hcop, hdvd, hLR⟩
  set D : Polynomial ℚ := qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (n - 1) ^ 3
  have hD_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) D =
      (qPoch (RatFunc.X ^ 4 : RatFunc ℚ) (RatFunc.X ^ 4) (n - 1)) ^ 3 := by
    simp only [D, map_pow, qPoch_map, RatFunc.algebraMap_X]
  have hden_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) den ≠ 0 := by
    intro hz
    exact hden_ne_poly (RatFunc.algebraMap_injective ℚ (by simpa [map_zero] using hz))
  have heq_poly : den * (N_poly n).eval 2 = D * num := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, map_mul, eval_two_N_poly_ratFunc hn, hLR, ← hD_map]
    rw [← mul_assoc, mul_comm (algebraMap _ _ den), mul_assoc,
      mul_div_cancel₀ _ hden_ne]
  have hdvd_mul : qInt (X : Polynomial ℚ) n * cyclotomic n ℚ ^ 3 ∣ den * (N_poly n).eval 2 := by
    rw [heq_poly]
    exact dvd_mul_of_dvd_right hdvd D
  exact hcop.symm.dvd_of_dvd_mul_left hdvd_mul

end FinalAssembly

end GuoWang

#print axioms GuoWang.guo_wang_2501_09626_conj1
#print axioms GuoWang.guo_wang_2501_09626_conj1_poly
