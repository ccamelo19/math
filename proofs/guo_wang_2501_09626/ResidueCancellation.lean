import GuoWang.DivisorVanishing

/-!
# Residue / Pole Cancellation at Primitive Roots of Unity (Lemma 3.2)

We work purely algebraically in `Polynomial (Polynomial ℚ)` (polynomials in `x = a + a⁻¹`
with coefficients in `ℚ[q]`), defining the cleared-denominator polynomials `N_L n`, `N_R n`,
and `N_poly n = N_L n - N_R n`.

For a primitive `n`-th root of unity `ζ : ℂ`:
- `evalAtQ ζ P : Polynomial ℂ` evaluates each `ℚ[q]`-coefficient at `q = ζ`.
- `derivQAt ζ P : Polynomial ℂ` evaluates the `q`-derivative of each `ℚ[q]`-coefficient at `q = ζ`.

This avoids all analytic limits and Laurent series: `Φ_n(q)^2` divides every coefficient of
`N_poly n` iff `evalAtQ ζ (N_poly n) = 0` and `derivQAt ζ (N_poly n) = 0`.
-/

open Finset Polynomial BigOperators

namespace GuoWang

section PolyDerivCalculus

/-- Evaluate the `ℚ[q]`-coefficients of `P ∈ ℚ[q][x]` at `ζ : ℂ`. -/
noncomputable def evalAtQ (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) : Polynomial ℂ :=
  P.map (aeval ζ).toRingHom

/-- Differentiate each `ℚ[q]`-coefficient of `P ∈ ℚ[q][x]` with respect to `q` and evaluate at `ζ : ℂ`. -/
noncomputable def derivQAt (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) : Polynomial ℂ :=
  ∑ i ∈ range (P.natDegree + 1), C (aeval ζ (derivative (P.coeff i))) * X ^ i

lemma coeff_evalAtQ (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) (i : ℕ) :
    (evalAtQ ζ P).coeff i = aeval ζ (P.coeff i) := by
  simp [evalAtQ]

lemma coeff_derivQAt (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) (i : ℕ) :
    (derivQAt ζ P).coeff i = aeval ζ (derivative (P.coeff i)) := by
  unfold derivQAt
  rw [finset_sum_coeff]
  by_cases hi : i < P.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hji
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hji]
    · intro hni; exact absurd (mem_range.mpr hi) hni
  · have hcoeff0 : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hcoeff0, derivative_zero, map_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    simp [coeff_C_mul, coeff_X_pow, show i ≠ j by omega]

lemma evalAtQ_zero (ζ : ℂ) : evalAtQ ζ 0 = 0 := by simp [evalAtQ]
lemma evalAtQ_one (ζ : ℂ) : evalAtQ ζ 1 = 1 := by simp [evalAtQ]
lemma evalAtQ_C (ζ : ℂ) (p : Polynomial ℚ) : evalAtQ ζ (C p) = C (aeval ζ p) := by simp [evalAtQ]
lemma evalAtQ_X (ζ : ℂ) : evalAtQ ζ X = X := by simp [evalAtQ]
lemma evalAtQ_add (ζ : ℂ) (P Q : Polynomial (Polynomial ℚ)) :
    evalAtQ ζ (P + Q) = evalAtQ ζ P + evalAtQ ζ Q := by simp [evalAtQ]
lemma evalAtQ_sub (ζ : ℂ) (P Q : Polynomial (Polynomial ℚ)) :
    evalAtQ ζ (P - Q) = evalAtQ ζ P - evalAtQ ζ Q := by simp [evalAtQ]
lemma evalAtQ_neg (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) :
    evalAtQ ζ (-P) = -evalAtQ ζ P := by simp [evalAtQ]
lemma evalAtQ_mul (ζ : ℂ) (P Q : Polynomial (Polynomial ℚ)) :
    evalAtQ ζ (P * Q) = evalAtQ ζ P * evalAtQ ζ Q := by simp [evalAtQ]
lemma evalAtQ_pow (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) (k : ℕ) :
    evalAtQ ζ (P ^ k) = (evalAtQ ζ P) ^ k := by simp [evalAtQ]
lemma evalAtQ_sum {ι : Type*} (ζ : ℂ) (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ)) :
    evalAtQ ζ (∑ i ∈ s, f i) = ∑ i ∈ s, evalAtQ ζ (f i) := by
  simp [evalAtQ, Polynomial.map_sum]
lemma evalAtQ_prod {ι : Type*} (ζ : ℂ) (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ)) :
    evalAtQ ζ (∏ i ∈ s, f i) = ∏ i ∈ s, evalAtQ ζ (f i) := by
  simp [evalAtQ, Polynomial.map_prod]

lemma derivQAt_zero (ζ : ℂ) : derivQAt ζ 0 = 0 := by
  ext i; simp [coeff_derivQAt]

lemma derivQAt_one (ζ : ℂ) : derivQAt ζ 1 = 0 := by
  ext i
  rw [coeff_derivQAt, coeff_one]
  split_ifs <;> simp

lemma derivQAt_C (ζ : ℂ) (p : Polynomial ℚ) : derivQAt ζ (C p) = C (aeval ζ (derivative p)) := by
  ext i
  rw [coeff_derivQAt, coeff_C, coeff_C]
  split_ifs <;> simp

lemma derivQAt_X (ζ : ℂ) : derivQAt ζ X = 0 := by
  ext i
  rw [coeff_derivQAt, coeff_X]
  split_ifs <;> simp

lemma derivQAt_add (ζ : ℂ) (P Q : Polynomial (Polynomial ℚ)) :
    derivQAt ζ (P + Q) = derivQAt ζ P + derivQAt ζ Q := by
  ext i
  simp [coeff_derivQAt]

lemma derivQAt_sub (ζ : ℂ) (P Q : Polynomial (Polynomial ℚ)) :
    derivQAt ζ (P - Q) = derivQAt ζ P - derivQAt ζ Q := by
  ext i
  simp [coeff_derivQAt]

lemma derivQAt_neg (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) :
    derivQAt ζ (-P) = -derivQAt ζ P := by
  ext i
  simp [coeff_derivQAt]

lemma derivQAt_sum {ι : Type*} (ζ : ℂ) (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ)) :
    derivQAt ζ (∑ i ∈ s, f i) = ∑ i ∈ s, derivQAt ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivQAt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, derivQAt_add, ih, Finset.sum_insert ha]

lemma derivQAt_mul (ζ : ℂ) (P Q : Polynomial (Polynomial ℚ)) :
    derivQAt ζ (P * Q) = derivQAt ζ P * evalAtQ ζ Q + evalAtQ ζ P * derivQAt ζ Q := by
  ext n
  rw [coeff_derivQAt, coeff_add, coeff_mul, coeff_mul, coeff_mul]
  simp only [derivative_sum, map_sum, derivative_mul, map_add, map_mul,
    coeff_derivQAt, coeff_evalAtQ, Finset.sum_add_distrib]

lemma derivQAt_derivative (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) :
    (derivQAt ζ P).derivative = derivQAt ζ P.derivative := by
  ext i
  rw [coeff_derivative, coeff_derivQAt, coeff_derivQAt, coeff_derivative]
  simp [map_mul, map_add, map_natCast, map_one]

lemma natDegree_derivQAt_le (ζ : ℂ) (P : Polynomial (Polynomial ℚ)) :
    (derivQAt ζ P).natDegree ≤ P.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_derivQAt, coeff_eq_zero_of_natDegree_lt hi, derivative_zero, map_zero]

/-- Two vanishing factors at `(ζ, x₀)` kill `eval x₀ (derivQAt ζ (F * G * U))`. -/
lemma derivQAt_mul2_eval_zero (ζ x₀ : ℂ) (F G U : Polynomial (Polynomial ℚ))
    (hF : (evalAtQ ζ F).eval x₀ = 0) (hG : (evalAtQ ζ G).eval x₀ = 0) :
    (derivQAt ζ (F * G * U)).eval x₀ = 0 := by
  rw [derivQAt_mul, derivQAt_mul, evalAtQ_mul]
  simp [hF, hG]

/-- Two vanishing factors at `(ζ, x₀)` give the exact mixed-partial formula for
`(derivQAt ζ (F * G * U)).derivative.eval x₀`. -/
lemma derivQAt_deriv_mul2_eval (ζ x₀ : ℂ) (F G U : Polynomial (Polynomial ℚ))
    (hF : (evalAtQ ζ F).eval x₀ = 0) (hG : (evalAtQ ζ G).eval x₀ = 0) :
    (derivQAt ζ (F * G * U)).derivative.eval x₀ =
      ((derivQAt ζ F).eval x₀ * (evalAtQ ζ G).derivative.eval x₀ +
        (evalAtQ ζ F).derivative.eval x₀ * (derivQAt ζ G).eval x₀) *
      (evalAtQ ζ U).eval x₀ := by
  rw [derivQAt_mul, derivQAt_mul, evalAtQ_mul]
  simp only [derivative_add, derivative_mul, eval_add, eval_mul, hF, hG,
    zero_mul, mul_zero, add_zero, zero_add]

/-- Three vanishing factors at `(ζ, x₀)` kill `(derivQAt ζ (F * G * H * U)).derivative.eval x₀`. -/
lemma derivQAt_deriv_mul3_eval_zero (ζ x₀ : ℂ) (F G H U : Polynomial (Polynomial ℚ))
    (hF : (evalAtQ ζ F).eval x₀ = 0) (hG : (evalAtQ ζ G).eval x₀ = 0)
    (hH : (evalAtQ ζ H).eval x₀ = 0) :
    (derivQAt ζ (F * G * H * U)).derivative.eval x₀ = 0 := by
  rw [mul_assoc (F * G) H U, derivQAt_deriv_mul2_eval ζ x₀ F G (H * U) hF hG,
    evalAtQ_mul, eval_mul, hH, zero_mul, mul_zero]

/-- If `evalAtQ ζ P = 0` for a primitive `n`-th root of unity `ζ`, then `Φ_n(q)` divides
every coefficient of `P`. -/
lemma cyclotomic_dvd_coeff_of_evalAtQ_zero {n : ℕ} (hn : 0 < n)
    (P : Polynomial (Polynomial ℚ))
    (hP : evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) P = 0) (i : ℕ) :
    cyclotomic n ℚ ∣ P.coeff i := by
  have h0 : aeval (Complex.exp (2 * Real.pi * Complex.I / n)) (P.coeff i) = 0 := by
    have := congr_arg (fun f => f.coeff i) hP
    simpa [coeff_evalAtQ] using this
  exact cyclotomic_dvd_of_aeval_exp_eq_zero hn h0

/-- If `evalAtQ ζ P = 0` and `derivQAt ζ P = 0` for a primitive `n`-th root of unity `ζ`,
then `Φ_n(q)^2` divides every coefficient of `P`. -/
lemma cyclotomic_sq_dvd_coeff_of_derivQAt_zero {n : ℕ} (hn : 0 < n)
    (P : Polynomial (Polynomial ℚ))
    (hP0 : evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) P = 0)
    (hP1 : derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) P = 0) (i : ℕ) :
    (cyclotomic n ℚ) ^ 2 ∣ P.coeff i := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  rcases cyclotomic_dvd_coeff_of_evalAtQ_zero hn P hP0 i with ⟨g, hg⟩
  have h1 : aeval ζ (derivative (P.coeff i)) = 0 := by
    have := congr_arg (fun f => f.coeff i) hP1
    simpa [coeff_derivQAt] using this
  rw [hg, derivative_mul, map_add, map_mul, map_mul] at h1
  have hΦ0 : aeval ζ (cyclotomic n ℚ) = 0 := by
    have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have hmap : (cyclotomic n ℚ).map (algebraMap ℚ ℂ) = cyclotomic n ℂ := map_cyclotomic n _
    rw [aeval_def, ← eval_map, hmap]
    exact hprim.isRoot_cyclotomic hn
  rw [hΦ0, zero_mul, add_zero] at h1
  have hΦ'_ne : aeval ζ (derivative (cyclotomic n ℚ)) ≠ 0 := by
    intro h0
    have hdvd : cyclotomic n ℚ ∣ derivative (cyclotomic n ℚ) :=
      cyclotomic_dvd_of_aeval_exp_eq_zero hn h0
    have hirr : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat hn
    have hdeg_pos : 0 < (cyclotomic n ℚ).natDegree := by
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hn
    have hd_ne : derivative (cyclotomic n ℚ) ≠ 0 := by
      intro hdz
      have hconst := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdz)
      have : (cyclotomic n ℚ).natDegree = 0 := by rw [hconst, natDegree_C]
      omega
    have hle : (cyclotomic n ℚ).natDegree ≤ (derivative (cyclotomic n ℚ)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hd_ne
    have hlt : (derivative (cyclotomic n ℚ)).natDegree < (cyclotomic n ℚ).natDegree :=
      Polynomial.natDegree_derivative_lt (by omega)
    omega
  have hg0 : aeval ζ g = 0 := (mul_eq_zero.mp h1).resolve_left hΦ'_ne
  rcases cyclotomic_dvd_of_aeval_exp_eq_zero hn hg0 with ⟨h, hh⟩
  refine ⟨h, ?_⟩
  rw [hg, hh, sq, mul_assoc]

/-- Criterion for `(X - C x₀)^2 ∣ f` in `Polynomial ℂ`: both `f.eval x₀ = 0` and
`f.derivative.eval x₀ = 0`. -/
lemma X_sub_C_sq_dvd_of_eval_and_deriv {f : Polynomial ℂ} {x₀ : ℂ}
    (h0 : f.eval x₀ = 0) (h1 : f.derivative.eval x₀ = 0) :
    (X - C x₀) ^ 2 ∣ f := by
  rcases Polynomial.dvd_iff_isRoot.mpr h0 with ⟨g, rfl⟩
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h1
  rcases Polynomial.dvd_iff_isRoot.mpr h1 with ⟨h, rfl⟩
  refine ⟨h, ?_⟩
  ring

end PolyDerivCalculus

section DeformedPolynomials

/-- Symmetric `q`-Pochhammer factor in `x = a + a⁻¹` over `Polynomial ℚ`:
`symPoch a0 step k = ∏_{j=0}^{k-1} (1 + q^(2*(a0 + step*j)) - q^(a0 + step*j) * x)`. -/
noncomputable def symPoch (a0 step k : ℕ) : Polynomial (Polynomial ℚ) :=
  ∏ j ∈ range k,
    (C (1 + (X : Polynomial ℚ) ^ (2 * (a0 + step * j))) -
      C ((X : Polynomial ℚ) ^ (a0 + step * j)) * X)

/-- Tail of the symmetric denominator `D_n(q; x)` from index `k` to `n - 2`:
`tailD n k = ∏_{i=k}^{n-2} (1 + q^(8*(i+1)) - q^(4*(i+1)) * x)`. -/
noncomputable def tailD (n k : ℕ) : Polynomial (Polynomial ℚ) :=
  ∏ i ∈ Finset.Ico k (n - 1),
    (C (1 + (X : Polynomial ℚ) ^ (8 * (i + 1))) -
      C ((X : Polynomial ℚ) ^ (4 * (i + 1))) * X)

/-- Tail of the base denominator `(q^4; q^4)_{n-1}` from index `k` to `n - 2`:
`tailQ n k = (q^(4*(k+1)); q^4)_{n - 1 - k} ∈ ℚ[q]`. -/
noncomputable def tailQ (n k : ℕ) : Polynomial ℚ :=
  qPoch ((X : Polynomial ℚ) ^ (4 * (k + 1))) (X ^ 4) (n - 1 - k)

/-- The `k`-th cleared-denominator term of `L_n(q; a)` in `ℚ[q][x]`. -/
noncomputable def termNL (n k : ℕ) : Polynomial (Polynomial ℚ) :=
  C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) * qPoch X (X ^ 2) k *
    tailQ n k * X ^ (3 * k * k)) * symPoch 1 2 k * tailD n k

/-- The `k`-th cleared-denominator term of `R_n(q; a)` in `ℚ[q][x]`. -/
noncomputable def termNR (n k : ℕ) : Polynomial (Polynomial ℚ) :=
  C ((-1 : Polynomial ℚ) ^ k * qInt X (8 * k + 1) * qPoch X (X ^ 4) k *
    tailQ n k * X ^ (2 * k * k + k)) * symPoch 1 4 k * tailD n k

/-- Cleared-denominator `L`-polynomial `N_L n ∈ ℚ[q][x]`. -/
noncomputable def N_L (n : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ range n, termNL n k

/-- Cleared-denominator `R`-polynomial `N_R n ∈ ℚ[q][x]`. -/
noncomputable def N_R (n : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ range n, termNR n k

/-- Cleared-denominator difference `N_poly n = N_L n - N_R n ∈ ℚ[q][x]`. -/
noncomputable def N_poly (n : ℕ) : Polynomial (Polynomial ℚ) :=
  N_L n - N_R n

lemma natDegree_linear_factor_le (p r : Polynomial ℚ) :
    (C p - C r * (X : Polynomial (Polynomial ℚ))).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_mul_le).trans (by simp)

lemma natDegree_symPoch_le (a0 step k : ℕ) : (symPoch a0 step k).natDegree ≤ k := by
  unfold symPoch
  have h1 := Polynomial.natDegree_prod_le (range k)
    (fun j => C (1 + (X : Polynomial ℚ) ^ (2 * (a0 + step * j))) -
      C ((X : Polynomial ℚ) ^ (a0 + step * j)) * (X : Polynomial (Polynomial ℚ)))
  refine h1.trans ?_
  calc ∑ j ∈ range k, (C (1 + (X : Polynomial ℚ) ^ (2 * (a0 + step * j))) -
          C ((X : Polynomial ℚ) ^ (a0 + step * j)) * (X : Polynomial (Polynomial ℚ))).natDegree
      ≤ ∑ _j ∈ range k, 1 := Finset.sum_le_sum fun _ _ => natDegree_linear_factor_le _ _
    _ = k := by simp

lemma natDegree_tailD_le (n k : ℕ) : (tailD n k).natDegree ≤ n - 1 - k := by
  unfold tailD
  have h1 := Polynomial.natDegree_prod_le (Finset.Ico k (n - 1))
    (fun i => C (1 + (X : Polynomial ℚ) ^ (8 * (i + 1))) -
      C ((X : Polynomial ℚ) ^ (4 * (i + 1))) * (X : Polynomial (Polynomial ℚ)))
  refine h1.trans ?_
  calc ∑ i ∈ Finset.Ico k (n - 1), (C (1 + (X : Polynomial ℚ) ^ (8 * (i + 1))) -
          C ((X : Polynomial ℚ) ^ (4 * (i + 1))) * (X : Polynomial (Polynomial ℚ))).natDegree
      ≤ ∑ _i ∈ Finset.Ico k (n - 1), 1 := Finset.sum_le_sum fun _ _ => natDegree_linear_factor_le _ _
    _ = n - 1 - k := by simp

lemma natDegree_termNL_le {n k : ℕ} (hk : k < n) : (termNL n k).natDegree ≤ n - 1 := by
  unfold termNL
  calc (C _ * symPoch 1 2 k * tailD n k).natDegree
      ≤ (C _ * symPoch 1 2 k).natDegree + (tailD n k).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((C _).natDegree + (symPoch 1 2 k).natDegree) + (tailD n k).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ (0 + k) + (n - 1 - k) := by
        rw [natDegree_C]
        exact Nat.add_le_add (Nat.add_le_add_left (natDegree_symPoch_le 1 2 k) 0)
          (natDegree_tailD_le n k)
    _ = n - 1 := by omega

lemma natDegree_termNR_le {n k : ℕ} (hk : k < n) : (termNR n k).natDegree ≤ n - 1 := by
  unfold termNR
  calc (C _ * symPoch 1 4 k * tailD n k).natDegree
      ≤ (C _ * symPoch 1 4 k).natDegree + (tailD n k).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((C _).natDegree + (symPoch 1 4 k).natDegree) + (tailD n k).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ (0 + k) + (n - 1 - k) := by
        rw [natDegree_C]
        exact Nat.add_le_add (Nat.add_le_add_left (natDegree_symPoch_le 1 4 k) 0)
          (natDegree_tailD_le n k)
    _ = n - 1 := by omega

lemma natDegree_N_L_le (n : ℕ) : (N_L n).natDegree ≤ n - 1 := by
  unfold N_L
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
    natDegree_termNL_le (mem_range.mp hk)

lemma natDegree_N_R_le (n : ℕ) : (N_R n).natDegree ≤ n - 1 := by
  unfold N_R
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
    natDegree_termNR_le (mem_range.mp hk)

lemma natDegree_N_poly_le (n : ℕ) : (N_poly n).natDegree ≤ n - 1 := by
  unfold N_poly
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_N_L_le n) (natDegree_N_R_le n))

/-- Product of `qPoch (X^4) (X^4) k` and `tailQ n k` equals `qPoch (X^4) (X^4) (n - 1)` for `k < n`. -/
lemma qPoch_mul_tailQ {n k : ℕ} (hk : k < n) :
    qPoch ((X : Polynomial ℚ) ^ 4) (X ^ 4) k * tailQ n k =
      qPoch ((X : Polynomial ℚ) ^ 4) (X ^ 4) (n - 1) := by
  unfold tailQ
  have h1 : (X : Polynomial ℚ) ^ (4 * (k + 1)) = X ^ 4 * (X ^ 4) ^ k := by ring
  rw [h1, ← qPoch_add, show k + (n - 1 - k) = n - 1 by omega]

/-- Product of `symPoch 4 4 k` and `tailD n k` equals `symPoch 4 4 (n - 1)` for `k < n`. -/
lemma symPoch_mul_tailD {n k : ℕ} (hk : k < n) :
    symPoch 4 4 k * tailD n k = symPoch 4 4 (n - 1) := by
  unfold symPoch tailD
  have hcongr : ∀ i, 4 + 4 * i = 4 * (i + 1) := fun i => by ring
  have h2congr : ∀ i, 2 * (4 * (i + 1)) = 8 * (i + 1) := fun i => by ring
  simp only [hcongr, h2congr]
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.prod_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ n - 1)]

/-- Evaluation of `symPoch a0 step k` at `x = 2` in `Polynomial ℚ` is `(qPoch (X^a0) (X^step) k)^2`. -/
lemma eval_two_symPoch (a0 step k : ℕ) :
    (symPoch a0 step k).eval (2 : Polynomial ℚ) =
      (qPoch ((X : Polynomial ℚ) ^ a0) (X ^ step) k) ^ 2 := by
  unfold symPoch qPoch
  rw [eval_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [eval_sub, eval_C, eval_mul, eval_X]
  have hpow : (X : Polynomial ℚ) ^ (a0 + step * j) = X ^ a0 * (X ^ step) ^ j := by ring
  have hpow2 : (X : Polynomial ℚ) ^ (2 * (a0 + step * j)) = (X ^ a0 * (X ^ step) ^ j) ^ 2 := by ring
  rw [hpow, hpow2]; ring

/-- Evaluation of `N_poly n` at `x = 2` in `RatFunc ℚ` equals
`((qPoch (q^4) (q^4) (n - 1))^3) * (L_rat n - R_rat n)`. -/
lemma eval_two_N_poly_ratFunc {n : ℕ} (hn : 0 < n) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) ((N_poly n).eval 2) =
      (qPoch (RatFunc.X ^ 4 : RatFunc ℚ) (RatFunc.X ^ 4) (n - 1)) ^ 3 * (L_rat n - R_rat n) := by
  set q : RatFunc ℚ := RatFunc.X
  have hq_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) X = q := RatFunc.algebraMap_X
  have hQ_ne : ∀ k < n, qPoch (q ^ 4) (q ^ 4) k ≠ 0 := by
    intro k _
    unfold qPoch
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have : q ^ 4 * (q ^ 4) ^ j = q ^ ((4 * (j + 1) : ℕ) : ℤ) := by
      rw [zpow_natCast]; ring
    rw [this]
    exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
  have hN_L : algebraMap (Polynomial ℚ) (RatFunc ℚ) ((N_L n).eval 2) =
      (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 * L_rat n := by
    unfold N_L L_rat
    rw [eval_finset_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := mem_range.mp hk
    have hD : (tailD n k).eval 2 * (qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) k) ^ 2 =
        (qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (n - 1)) ^ 2 := by
      have h1 := congr_arg (Polynomial.eval (2 : Polynomial ℚ)) (symPoch_mul_tailD hk')
      rw [eval_mul, eval_two_symPoch, eval_two_symPoch] at h1
      rw [mul_comm]; exact h1
    have hQ : qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) k * tailQ n k =
        qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (n - 1) := qPoch_mul_tailQ hk'
    have hD_rf := congr_arg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hD
    have hQ_rf := congr_arg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hQ
    simp only [map_mul, map_pow, qPoch_map, hq_map] at hD_rf hQ_rf
    unfold termNL
    simp only [eval_mul, eval_C, eval_two_symPoch]
    simp only [pow_one, map_mul, map_pow, map_neg, map_one, qInt_map, qPoch_map, hq_map]
    have hQk : qPoch (q ^ 4) (q ^ 4) k ≠ 0 := hQ_ne k hk'
    apply mul_right_cancel₀ (pow_ne_zero 3 hQk)
    have hcomb : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((tailD n k).eval 2)) *
        (qPoch (q ^ 4) (q ^ 4) k) ^ 3 =
        (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 := by
      calc (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) ((tailD n k).eval 2)) *
            (qPoch (q ^ 4) (q ^ 4) k) ^ 3
          = (qPoch (q ^ 4) (q ^ 4) k * algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k)) *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) ((tailD n k).eval 2) *
              (qPoch (q ^ 4) (q ^ 4) k) ^ 2) := by ring
        _ = qPoch (q ^ 4) (q ^ 4) (n - 1) * (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 2 := by
            rw [hQ_rf, hD_rf]
        _ = (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 := by ring
    have hdiv : ∀ (A B C : RatFunc ℚ), C ≠ 0 → A / C * B * C = A * B := by
      intro A B C hC; rw [mul_right_comm, div_mul_cancel₀ _ hC]
    rw [show (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 *
        ((-1) ^ k * qInt q (6 * k + 1) * qPoch q (q ^ 2) k ^ 3 / qPoch (q ^ 4) (q ^ 4) k ^ 3 *
          q ^ (3 * k * k)) * qPoch (q ^ 4) (q ^ 4) k ^ 3 =
        (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 *
        ((-1) ^ k * qInt q (6 * k + 1) * qPoch q (q ^ 2) k ^ 3 / qPoch (q ^ 4) (q ^ 4) k ^ 3 *
          q ^ (3 * k * k) * qPoch (q ^ 4) (q ^ 4) k ^ 3) by ring]
    rw [hdiv _ _ _ (pow_ne_zero 3 hQk), ← hcomb]
    ring
  have hN_R : algebraMap (Polynomial ℚ) (RatFunc ℚ) ((N_R n).eval 2) =
      (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 * R_rat n := by
    unfold N_R R_rat
    rw [eval_finset_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := mem_range.mp hk
    have hD : (tailD n k).eval 2 * (qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) k) ^ 2 =
        (qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (n - 1)) ^ 2 := by
      have h1 := congr_arg (Polynomial.eval (2 : Polynomial ℚ)) (symPoch_mul_tailD hk')
      rw [eval_mul, eval_two_symPoch, eval_two_symPoch] at h1
      rw [mul_comm]; exact h1
    have hQ : qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) k * tailQ n k =
        qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (n - 1) := qPoch_mul_tailQ hk'
    have hD_rf := congr_arg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hD
    have hQ_rf := congr_arg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hQ
    simp only [map_mul, map_pow, qPoch_map, hq_map] at hD_rf hQ_rf
    unfold termNR
    simp only [eval_mul, eval_C, eval_two_symPoch]
    simp only [pow_one, map_mul, map_pow, map_neg, map_one, qInt_map, qPoch_map, hq_map]
    have hQk : qPoch (q ^ 4) (q ^ 4) k ≠ 0 := hQ_ne k hk'
    apply mul_right_cancel₀ (pow_ne_zero 3 hQk)
    have hcomb : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((tailD n k).eval 2)) *
        (qPoch (q ^ 4) (q ^ 4) k) ^ 3 =
        (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 := by
      calc (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) ((tailD n k).eval 2)) *
            (qPoch (q ^ 4) (q ^ 4) k) ^ 3
          = (qPoch (q ^ 4) (q ^ 4) k * algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k)) *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) ((tailD n k).eval 2) *
              (qPoch (q ^ 4) (q ^ 4) k) ^ 2) := by ring
        _ = qPoch (q ^ 4) (q ^ 4) (n - 1) * (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 2 := by
            rw [hQ_rf, hD_rf]
        _ = (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 := by ring
    have hdiv : ∀ (A B C : RatFunc ℚ), C ≠ 0 → A / C * B * C = A * B := by
      intro A B C hC; rw [mul_right_comm, div_mul_cancel₀ _ hC]
    rw [show (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 *
        ((-1) ^ k * qInt q (8 * k + 1) * qPoch q (q ^ 4) k ^ 3 / qPoch (q ^ 4) (q ^ 4) k ^ 3 *
          q ^ (2 * k * k + k)) * qPoch (q ^ 4) (q ^ 4) k ^ 3 =
        (qPoch (q ^ 4) (q ^ 4) (n - 1)) ^ 3 *
        ((-1) ^ k * qInt q (8 * k + 1) * qPoch q (q ^ 4) k ^ 3 / qPoch (q ^ 4) (q ^ 4) k ^ 3 *
          q ^ (2 * k * k + k) * qPoch (q ^ 4) (q ^ 4) k ^ 3) by ring]
    rw [hdiv _ _ _ (pow_ne_zero 3 hQk), ← hcomb]
    ring
  unfold N_poly
  rw [eval_sub, map_sub, hN_L, hN_R, mul_sub]

/-- Evaluation of `symPoch a0 step k` at `x = a + a⁻¹` in any field `F` via a ring hom
`φ : Polynomial ℚ →+* F`. -/
lemma eval₂_symPoch_add_inv {F : Type*} [Field F] (φ : Polynomial ℚ →+* F)
    {a : F} (ha : a ≠ 0) (a0 step k : ℕ) :
    (symPoch a0 step k).eval₂ φ (a + a⁻¹) =
      qPoch (a * φ X ^ a0) (φ X ^ step) k * qPoch (a⁻¹ * φ X ^ a0) (φ X ^ step) k := by
  unfold symPoch qPoch
  rw [← coe_eval₂RingHom, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
  simp only [map_add, map_one, map_pow]
  have h1 : φ X ^ (a0 + step * j) = φ X ^ a0 * (φ X ^ step) ^ j := by ring
  have h2 : φ X ^ (2 * (a0 + step * j)) = (φ X ^ a0 * (φ X ^ step) ^ j) ^ 2 := by ring
  rw [h1, h2]
  field_simp [ha]
  ring

/-- **Lemma 2.1 (Terminating equality in `N_poly` form):**
For every `n` with `n % 4 = 1`, `1 < n`, and every `0 ≤ m ≤ (n - 1) / 2`,
evaluating `N_poly n` at `x = q^(4m+1) + q^(-(4m+1))` in `RatFunc ℚ` gives `0`. -/
theorem eval₂_N_poly_terminating {n m : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1)
    (hm : m ≤ (n - 1) / 2) :
    (N_poly n).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ))
      ((RatFunc.X : RatFunc ℚ) ^ (4 * m + 1) + ((RatFunc.X : RatFunc ℚ) ^ (4 * m + 1))⁻¹) = 0 := by
  set q : RatFunc ℚ := RatFunc.X
  set a : RatFunc ℚ := q ^ (4 * m + 1)
  have hq_ne : q ≠ 0 := RatFunc.X_ne_zero
  have ha_ne : a ≠ 0 := pow_ne_zero _ hq_ne
  have hq_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) X = q := RatFunc.algebraMap_X
  set Dtot : RatFunc ℚ :=
    qPoch (q ^ 4) (q ^ 4) (n - 1) * qPoch (a * q ^ 4) (q ^ 4) (n - 1) *
      qPoch (a⁻¹ * q ^ 4) (q ^ 4) (n - 1)
  -- Helper: denominator `qPoch (q^4) (q^4) k * qPoch (a*q^4) (q^4) k * qPoch (a⁻¹*q^4) (q^4) k ≠ 0`
  -- for all `k ≤ 2*m`!
  have hden_ne : ∀ k ≤ 2 * m,
      qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
        qPoch (a⁻¹ * q ^ 4) (q ^ 4) k ≠ 0 := by
    intro k _
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [show q ^ 4 * (q ^ 4) ^ j = q ^ ((4 * (j + 1) : ℕ) : ℤ) by rw [zpow_natCast]; ring]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
    · unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [show a * q ^ 4 * (q ^ 4) ^ j = q ^ ((4 * m + 1 + 4 * (j + 1) : ℕ) : ℤ) by
        dsimp only [a]; rw [zpow_natCast]; ring]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
    · unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have hpow : a⁻¹ * q ^ 4 * (q ^ 4) ^ j = q ^ (((4 * (j + 1) : ℕ) : ℤ) - ((4 * m + 1 : ℕ) : ℤ)) := by
        dsimp only [a]
        rw [zpow_sub₀ hq_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv]
        ring
      rw [hpow]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
  -- Show `N_L` evaluates to `Dtot * quadSum q q (2 * m)`!
  have hNL_eval : (N_L n).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹) =
      Dtot * quadSum q q (2 * m) := by
    unfold N_L quadSum
    rw [eval₂_finset_sum]
    have h2m_lt : 2 * m < n := by omega
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * m + 1 ≤ n))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hk_lt : k < n := by omega
      have hD_k : (tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹) *
          (qPoch (a * q ^ 4) (q ^ 4) k * qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) =
          qPoch (a * q ^ 4) (q ^ 4) (n - 1) * qPoch (a⁻¹ * q ^ 4) (q ^ 4) (n - 1) := by
        have h1 := congr_arg (Polynomial.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹))
          (symPoch_mul_tailD hk_lt)
        rw [eval₂_mul, eval₂_symPoch_add_inv _ ha_ne, eval₂_symPoch_add_inv _ ha_ne, hq_map] at h1
        rw [mul_comm]; exact h1
      have hQ_k := congr_arg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (qPoch_mul_tailQ hk_lt)
      simp only [map_mul, map_pow, qPoch_map, hq_map] at hQ_k
      have hcomb : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
          (tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹)) *
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) = Dtot := by
        calc (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
              (tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹)) *
              (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
                qPoch (a⁻¹ * q ^ 4) (q ^ 4) k)
            = (qPoch (q ^ 4) (q ^ 4) k * algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k)) *
              ((tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹) *
                (qPoch (a * q ^ 4) (q ^ 4) k * qPoch (a⁻¹ * q ^ 4) (q ^ 4) k)) := by ring
          _ = Dtot := by rw [hQ_k, hD_k]; dsimp only [Dtot]; ring
      -- Rewrite `termS q q (2*m) k` into the exact same parameters!
      have ha1 : a * q = q ^ (2 + 2 * (2 * m)) := by dsimp only [a]; ring
      have ha2 : a⁻¹ * q = q ^ (-((2 * (2 * m) : ℕ) : ℤ)) := by
        dsimp only [a]
        rw [zpow_neg, zpow_natCast, show 4 * m + 1 = 2 * (2 * m) + 1 by omega, pow_succ,
          mul_inv, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
      have ha3 : a * q ^ 4 = q * q ^ (4 + 2 * (2 * m)) := by dsimp only [a]; ring
      have ha4 : a⁻¹ * q ^ 4 = q * q ^ (2 - ((2 * (2 * m) : ℕ) : ℤ)) := by
        dsimp only [a]
        rw [zpow_sub₀ hq_ne, zpow_natCast, zpow_ofNat, div_eq_mul_inv]
        have h4m : q ^ (4 * m + 1) = q ^ (2 * (2 * m)) * q := by ring
        rw [h4m, mul_inv]
        field_simp [hq_ne]
      have hqint : (1 - q * q ^ (6 * k)) / (1 - q) = qInt q (6 * k + 1) := by
        have h1q : (1 : RatFunc ℚ) - q ≠ 0 := by
          rw [← zpow_one q]; exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
        apply mul_right_cancel₀ h1q
        rw [div_mul_cancel₀ _ h1q, qInt_mul_one_sub]
        ring
      unfold termNL termS
      simp only [eval₂_mul, eval₂_C, eval₂_symPoch_add_inv _ ha_ne]
      simp only [map_mul, map_pow, map_neg, map_one, qInt_map, qPoch_map, hq_map, pow_one]
      rw [← ha1, ← ha2, ← ha3, ← ha4, div_self hq_ne, one_pow, mul_one,
        mul_div_assoc ((-1 : RatFunc ℚ) ^ k), hqint]
      apply mul_right_cancel₀ (hden_ne k hk_le)
      have hdiv : ∀ (A B C : RatFunc ℚ), C ≠ 0 → A / C * B * C = A * B := by
        intro A B C hC; rw [mul_right_comm, div_mul_cancel₀ _ hC]
      rw [show Dtot * ((-1) ^ k * qInt q (6 * k + 1) *
          (qPoch q (q ^ 2) k * qPoch (a * q) (q ^ 2) k * qPoch (a⁻¹ * q) (q ^ 2) k) /
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a⁻¹ * q ^ 4) (q ^ 4) k *
            qPoch (a * q ^ 4) (q ^ 4) k) * q ^ (3 * k * k)) *
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) =
          Dtot * ((-1) ^ k * qInt q (6 * k + 1) *
          (qPoch q (q ^ 2) k * qPoch (a * q) (q ^ 2) k * qPoch (a⁻¹ * q) (q ^ 2) k) /
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) * q ^ (3 * k * k) *
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k)) by ring]
      rw [hdiv _ _ _ (hden_ne k hk_le), ← hcomb]
      ring
    · intro k hk hnk
      have hk_gt : 2 * m < k := by rw [mem_range] at hk hnk; omega
      unfold termNL
      simp only [eval₂_mul, eval₂_C, eval₂_symPoch_add_inv _ ha_ne, hq_map, pow_one]
      have hzero : qPoch (a⁻¹ * q) (q ^ 2) k = 0 := by
        refine qPoch_eq_zero_of_exists ⟨2 * m, hk_gt, ?_⟩
        dsimp only [a]
        have h1 : q ^ (4 * m + 1) = q * (q ^ 2) ^ (2 * m) := by ring
        rw [mul_assoc, ← h1, inv_mul_cancel₀ (pow_ne_zero _ hq_ne)]
      rw [hzero, mul_zero, mul_zero, zero_mul]
  -- Show `N_R` evaluates to `Dtot * ∑ k ∈ range (m + 1), term65 q (a * q) (q^4) m k`!
  have hNR_eval : (N_R n).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹) =
      Dtot * ∑ k ∈ range (m + 1), term65 q (a * q) (q ^ 4) m k := by
    unfold N_R
    rw [eval₂_finset_sum]
    have hm_lt : m < n := by omega
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hk_lt : k < n := by omega
      have hD_k : (tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹) *
          (qPoch (a * q ^ 4) (q ^ 4) k * qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) =
          qPoch (a * q ^ 4) (q ^ 4) (n - 1) * qPoch (a⁻¹ * q ^ 4) (q ^ 4) (n - 1) := by
        have h1 := congr_arg (Polynomial.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹))
          (symPoch_mul_tailD hk_lt)
        rw [eval₂_mul, eval₂_symPoch_add_inv _ ha_ne, eval₂_symPoch_add_inv _ ha_ne, hq_map] at h1
        rw [mul_comm]; exact h1
      have hQ_k := congr_arg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (qPoch_mul_tailQ hk_lt)
      simp only [map_mul, map_pow, qPoch_map, hq_map] at hQ_k
      have hcomb : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
          (tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹)) *
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) = Dtot := by
        calc (algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k) *
              (tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹)) *
              (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
                qPoch (a⁻¹ * q ^ 4) (q ^ 4) k)
            = (qPoch (q ^ 4) (q ^ 4) k * algebraMap (Polynomial ℚ) (RatFunc ℚ) (tailQ n k)) *
              ((tailD n k).eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (a + a⁻¹) *
                (qPoch (a * q ^ 4) (q ^ 4) k * qPoch (a⁻¹ * q ^ 4) (q ^ 4) k)) := by ring
          _ = Dtot := by rw [hQ_k, hD_k]; dsimp only [Dtot]; ring
      have hqint : (1 - q * (q ^ 4) ^ (2 * k)) / (1 - q) = qInt q (8 * k + 1) := by
        have h1q : (1 : RatFunc ℚ) - q ≠ 0 := by
          rw [← zpow_one q]; exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
        apply mul_right_cancel₀ h1q
        rw [div_mul_cancel₀ _ h1q, qInt_mul_one_sub]
        ring
      have hb2 : (q ^ 4) ^ (-(m : ℤ)) = a⁻¹ * q := by
        dsimp only [a]
        rw [zpow_neg, zpow_natCast]
        field_simp [hq_ne]; ring
      have hb3 : q * q ^ 4 / (a * q) = a⁻¹ * q ^ 4 := by
        field_simp [hq_ne, ha_ne]
      have hb4 : q * (q ^ 4) ^ (m + 1) = a * q ^ 4 := by dsimp only [a]; ring
      have hfac : (a * q ^ 4 / (a * q)) ^ k * (q ^ 4) ^ (k * (k - 1) / 2) =
          q ^ (2 * k * k + k) := by
        have h1 : a * q ^ 4 / (a * q) = q ^ 3 := by
          field_simp [hq_ne, ha_ne]
        have h2 : (q ^ 4) ^ (k * (k - 1) / 2) = q ^ (2 * (k * (k - 1))) := by
          rw [← pow_mul]
          congr 1
          have hev : 2 ∣ k * (k - 1) := by
            cases k with
            | zero => simp
            | succ t =>
              simp only [Nat.add_sub_cancel]
              rw [mul_comm]
              exact (Nat.even_mul_succ_self t).two_dvd
          omega
        rw [h1, h2, ← pow_mul, ← pow_add]
        congr 1
        cases k with
        | zero => simp
        | succ t => simp only [Nat.add_sub_cancel]; ring
      unfold termNR term65
      simp only [eval₂_mul, eval₂_C, eval₂_symPoch_add_inv _ ha_ne]
      simp only [map_mul, map_pow, map_neg, map_one, qInt_map, qPoch_map, hq_map, pow_one]
      rw [hb2, hb3, hb4, mul_assoc (_ / _), hfac, mul_div_assoc ((-1 : RatFunc ℚ) ^ k), hqint]
      have hden_k : qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
          qPoch (a⁻¹ * q ^ 4) (q ^ 4) k ≠ 0 := hden_ne k (by omega)
      apply mul_right_cancel₀ hden_k
      have hdiv : ∀ (A B C : RatFunc ℚ), C ≠ 0 → A / C * B * C = A * B := by
        intro A B C hC; rw [mul_right_comm, div_mul_cancel₀ _ hC]
      rw [show Dtot * ((-1) ^ k * qInt q (8 * k + 1) *
          (qPoch q (q ^ 4) k * qPoch (a * q) (q ^ 4) k * qPoch (a⁻¹ * q) (q ^ 4) k) /
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a⁻¹ * q ^ 4) (q ^ 4) k *
            qPoch (a * q ^ 4) (q ^ 4) k) * q ^ (2 * k * k + k)) *
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) =
          Dtot * ((-1) ^ k * qInt q (8 * k + 1) *
          (qPoch q (q ^ 4) k * qPoch (a * q) (q ^ 4) k * qPoch (a⁻¹ * q) (q ^ 4) k) /
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k) * q ^ (2 * k * k + k) *
          (qPoch (q ^ 4) (q ^ 4) k * qPoch (a * q ^ 4) (q ^ 4) k *
            qPoch (a⁻¹ * q ^ 4) (q ^ 4) k)) by ring]
      rw [hdiv _ _ _ hden_k, ← hcomb]
      ring
    · intro k hk hnk
      have hk_gt : m < k := by rw [mem_range] at hk hnk; omega
      unfold termNR
      simp only [eval₂_mul, eval₂_C, eval₂_symPoch_add_inv _ ha_ne, hq_map, pow_one]
      have hzero : qPoch (a⁻¹ * q) (q ^ 4) k = 0 := by
        refine qPoch_eq_zero_of_exists ⟨m, hk_gt, ?_⟩
        dsimp only [a]
        have h1 : q ^ (4 * m + 1) = q * (q ^ 4) ^ m := by ring
        rw [mul_assoc, ← h1, inv_mul_cancel₀ (pow_ne_zero _ hq_ne)]
      rw [hzero, mul_zero, mul_zero, zero_mul]
  -- Now apply `quad_sum_eval` and `terminating_6phi5` and match their RHS!
  have hquad : quadSum q q (2 * m) = rhsS q q (2 * m) := by
    refine quad_sum_eval hq_ne (2 * m) q ?_ ?_
    · intro j hj1 _
      rw [← zpow_natCast q (2 * j)]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
    · intro j hje _ _
      rw [← zpow_one_add₀ hq_ne]
      rcases hje with ⟨t, rfl⟩
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
  have h65 : ∑ k ∈ range (m + 1), term65 q (a * q) (q ^ 4) m k = rhs65 q (a * q) (q ^ 4) m := by
    refine terminating_6phi5 (mul_ne_zero ha_ne hq_ne) (pow_ne_zero 4 hq_ne) ?_ m ?_ ?_ ?_
    · rw [← zpow_one q]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
    · intro j hj1 _
      rw [show (q ^ 4) ^ j = q ^ ((4 * j : ℕ) : ℤ) by rw [zpow_natCast]; ring]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
    · intro j hj1 _
      have hpow : q * (q ^ 4) ^ j / (a * q) = q ^ (((4 * j : ℕ) : ℤ) - ((4 * m + 1 : ℕ) : ℤ)) := by
        dsimp only [a]
        rw [zpow_sub₀ hq_ne, zpow_natCast, zpow_natCast]
        field_simp [hq_ne]; ring
      rw [hpow]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
    · intro j hj1 _
      rw [show q * (q ^ 4) ^ j = q ^ ((4 * j + 1 : ℕ) : ℤ) by rw [zpow_natCast]; ring]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
  have hrhs_eq : rhsS q q (2 * m) = rhs65 q (a * q) (q ^ 4) m := by
    unfold rhsS rhs65
    have hm_div : (2 * m + 1) / 2 = m := by omega
    rw [hm_div]
    have hnum : qPoch (q * q ^ (2 * (2 * m))) (q ^ 4)⁻¹ m = qPoch (q * q ^ 4) (q ^ 4) m := by
      unfold qPoch
      refine Finset.prod_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
      · intro k hk; rw [mem_range] at hk; exact ⟨m - 1 - k, mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [mem_range] at hj
        congr 1
        rw [inv_pow]
        have h1 : q * q ^ (2 * (2 * m)) = q * q ^ 4 * (q ^ 4) ^ (m - 1 - j) * (q ^ 4) ^ j := by
          have : 1 + 2 * (2 * m) = 1 + 4 + 4 * (m - 1 - j) + 4 * j := by omega
          calc q * q ^ (2 * (2 * m)) = q ^ (1 + 2 * (2 * m)) := by ring
            _ = q ^ (1 + 4 + 4 * (m - 1 - j) + 4 * j) := by rw [this]
            _ = q * q ^ 4 * (q ^ 4) ^ (m - 1 - j) * (q ^ 4) ^ j := by ring
        rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hq_ne)), mul_one]
    have hden : qPoch (q * q ^ (2 - ((2 * (2 * m) : ℕ) : ℤ))) (q ^ 4) m =
        qPoch (q * q ^ 4 / (a * q)) (q ^ 4) m := by
      congr 1
      dsimp only [a]
      rw [zpow_sub₀ hq_ne, zpow_natCast, zpow_ofNat]
      field_simp [hq_ne]; ring
    rw [hnum, hden]
  unfold N_poly
  rw [eval₂_sub, hNL_eval, hNR_eval, hquad, h65, hrhs_eq, sub_self]

end DeformedPolynomials

section VanishingAtZeta

/-- Linear factor symmetry: if `ζ^e₁ * ζ^e₂ = 1`, then
`1 + ζ^(2*e₂) - ζ^e₂ * X = ζ^(2*e₂) * (1 + ζ^(2*e₁) - ζ^e₁ * X)`. -/
lemma linFactor_neg_exp {ζ : ℂ} {e₁ e₂ : ℕ} (h : ζ ^ e₁ * ζ ^ e₂ = 1) :
    (C (1 + ζ ^ (2 * e₂)) - C (ζ ^ e₂) * X : Polynomial ℂ) =
      C (ζ ^ (2 * e₂)) * (C (1 + ζ ^ (2 * e₁)) - C (ζ ^ e₁) * X) := by
  have h2 : ζ ^ (2 * e₂) * ζ ^ (2 * e₁) = 1 := by
    calc ζ ^ (2 * e₂) * ζ ^ (2 * e₁) = (ζ ^ e₁ * ζ ^ e₂) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  have h1 : ζ ^ (2 * e₂) * ζ ^ e₁ = ζ ^ e₂ := by
    calc ζ ^ (2 * e₂) * ζ ^ e₁ = ζ ^ e₂ * (ζ ^ e₁ * ζ ^ e₂) := by ring
      _ = ζ ^ e₂ := by rw [h, mul_one]
  rw [mul_sub, ← C_mul, ← mul_assoc, ← C_mul, mul_add, mul_one, h2, h1, add_comm]

/-- Evaluate `evalAtQ ζ (symPoch a0 step k)` as a product of linear factors in `Polynomial ℂ`. -/
lemma evalAtQ_symPoch (ζ : ℂ) (a0 step k : ℕ) :
    evalAtQ ζ (symPoch a0 step k) =
      ∏ j ∈ range k, (C (1 + ζ ^ (2 * (a0 + step * j))) - C (ζ ^ (a0 + step * j)) * X) := by
  unfold symPoch
  rw [evalAtQ_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [evalAtQ_sub, evalAtQ_mul, evalAtQ_C, evalAtQ_C, evalAtQ_X]
  simp

/-- Evaluate `evalAtQ ζ (tailD n k)` as a product of linear factors in `Polynomial ℂ`. -/
lemma evalAtQ_tailD (ζ : ℂ) (n k : ℕ) :
    evalAtQ ζ (tailD n k) =
      ∏ i ∈ Finset.Ico k (n - 1), (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) := by
  unfold tailD
  rw [evalAtQ_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [evalAtQ_sub, evalAtQ_mul, evalAtQ_C, evalAtQ_C, evalAtQ_X]
  simp

/-- Helper: `(1 - ζ^e₂) = -ζ^e₂ * (1 - ζ^e₁)` when `ζ^e₁ * ζ^e₂ = 1`. -/
lemma one_sub_neg_exp {ζ : ℂ} {e₁ e₂ : ℕ} (h : ζ ^ e₁ * ζ ^ e₂ = 1) :
    (1 : ℂ) - ζ ^ e₂ = -ζ ^ e₂ * (1 - ζ ^ e₁) := by
  calc (1 : ℂ) - ζ ^ e₂ = ζ ^ e₁ * ζ ^ e₂ - ζ ^ e₂ := by rw [h]
    _ = -ζ ^ e₂ * (1 - ζ ^ e₁) := by ring

/-- Helper: `qInt ζ (8 * k' + 1) = -ζ^(-(8*k+1)) * qInt ζ (8 * k + 1)` when `n ∣ (8*k + 1) + (8*k' + 1)`. -/
lemma qInt_pair_neg {ζ : ℂ} {n a b : ℕ} (hn0 : 0 < n) (hζn : ζ ^ n = 1) (hζ1 : ζ ≠ 1)
    (hdvd : n ∣ a + b) :
    qInt ζ b = -(ζ ^ a)⁻¹ * qInt ζ a := by
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0] at hζn; simp [hn0.ne'] at hζn
  have hab : ζ ^ a * ζ ^ b = 1 := by
    rcases hdvd with ⟨t, ht⟩
    rw [← pow_add, ht, pow_mul, hζn, one_pow]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hζ1.symm)
  rw [qInt_mul_one_sub, mul_assoc, qInt_mul_one_sub]
  have hb : ζ ^ b = (ζ ^ a)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero a hζ_ne)
    rw [hab, mul_inv_cancel₀ (pow_ne_zero a hζ_ne)]
  rw [hb]
  have ha_ne : ζ ^ a ≠ 0 := pow_ne_zero a hζ_ne
  field_simp [ha_ne]
  ring

/-- Small head of `N_R`: sum over `k ≤ (n - 1) / 4` with common factor `tailD n ((n - 1) / 4)` removed. -/
noncomputable def N_R_head_small (n : ℕ) : Polynomial (Polynomial ℚ) :=
  let c := (n - 1) / 4
  ∑ k ∈ range (c + 1),
    C ((-1 : Polynomial ℚ) ^ k * qInt X (8 * k + 1) * qPoch X (X ^ 4) k *
      tailQ n k * X ^ (2 * k * k + k)) * symPoch 1 4 k *
      ∏ i ∈ Finset.Ico k c,
        (C (1 + (X : Polynomial ℚ) ^ (8 * (i + 1))) - C ((X : Polynomial ℚ) ^ (4 * (i + 1))) * X)

/-- `evalAtQ ζ (N_R_head_small n) = 0` by term-by-term pairing `k ↔ c - k`. -/
lemma evalAtQ_N_R_head_small_eq_zero {n : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1) :
    evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) (N_R_head_small n) = 0 := by
  have hn0 : 0 < n := by omega
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0.ne'
  generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hprim ⊢
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζ1 : ζ ≠ 1 := hprim.ne_one hn1
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  set c : ℕ := (n - 1) / 4
  have h4c1 : 4 * c + 1 = n := by omega
  unfold N_R_head_small
  dsimp only
  rw [evalAtQ_sum]
  set f : ℕ → Polynomial ℂ := fun k =>
    evalAtQ ζ (C ((-1 : Polynomial ℚ) ^ k * qInt X (8 * k + 1) * qPoch X (X ^ 4) k *
      tailQ n k * X ^ (2 * k * k + k)) * symPoch 1 4 k *
      ∏ i ∈ Finset.Ico k c,
        (C (1 + (X : Polynomial ℚ) ^ (8 * (i + 1))) - C ((X : Polynomial ℚ) ^ (4 * (i + 1))) * X))
  change ∑ k ∈ range (c + 1), f k = 0
  have hpair : ∀ k ∈ range (c + 1), f (c - k) = -f k := by
    intro k hk
    have hk_le : k ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hk)
    set k' : ℕ := c - k
    have hk'k : k' + k = c := by omega
    -- Simplify `f k` and `f k'`
    have hf_eq : ∀ m ≤ c, f m =
        C ((-1 : ℂ) ^ m * qInt ζ (8 * m + 1) * qPoch ζ (ζ ^ 4) m *
          qPoch (ζ ^ (4 * (m + 1))) (ζ ^ 4) (c - m) *
          qPoch (ζ ^ (4 * (c + 1))) (ζ ^ 4) (n - 1 - c) * ζ ^ (2 * m * m + m)) *
        ((∏ j ∈ range m, (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X)) *
          ∏ i ∈ Finset.Ico m c, (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X)) := by
      intro m hm
      dsimp only [f]
      rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C, evalAtQ_symPoch, evalAtQ_prod, mul_assoc]
      congr 1
      · congr 1
        simp only [map_mul, map_pow, map_neg, map_one, aeval_X]
        have hqi : aeval ζ (qInt (X : Polynomial ℚ) (8 * m + 1)) = qInt ζ (8 * m + 1) := by
          unfold qInt; simp
        have hqp1 : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 4) m) = qPoch ζ (ζ ^ 4) m := by
          unfold qPoch; simp
        have htail : aeval ζ (tailQ n m) =
            qPoch (ζ ^ (4 * (m + 1))) (ζ ^ 4) (c - m) *
            qPoch (ζ ^ (4 * (c + 1))) (ζ ^ 4) (n - 1 - c) := by
          unfold tailQ
          have hadd : n - 1 - m = (c - m) + (n - 1 - c) := by omega
          rw [hadd, qPoch_add, map_mul]
          congr 1
          · unfold qPoch; simp
          · unfold qPoch
            have hpow : (X : Polynomial ℚ) ^ (4 * (m + 1)) * (X ^ 4) ^ (c - m) = X ^ (4 * (c + 1)) := by
              have : 4 * (m + 1) + 4 * (c - m) = 4 * (c + 1) := by omega
              calc (X : Polynomial ℚ) ^ (4 * (m + 1)) * (X ^ 4) ^ (c - m)
                  = X ^ (4 * (m + 1) + 4 * (c - m)) := by ring
                _ = X ^ (4 * (c + 1)) := by rw [this]
            rw [hpow]; simp
        rw [hqi, hqp1, htail]; ring
      · congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [evalAtQ_sub, evalAtQ_mul, evalAtQ_C, evalAtQ_C, evalAtQ_X]; simp
    rw [hf_eq k' (by omega), hf_eq k hk_le, show c - k' = k by omega]
    -- Pair the `x`-polynomial factors!
    have hX1 : ∏ j ∈ range k', (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) =
        C (∏ j ∈ range k', ζ ^ (2 * (1 + 4 * j))) *
        ∏ i ∈ Finset.Ico k c, (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) := by
      have hbi : ∏ j ∈ range k', (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) =
          ∏ j ∈ range k', (C (ζ ^ (2 * (1 + 4 * j))) *
            (C (1 + ζ ^ (8 * (c - 1 - j + 1))) - C (ζ ^ (4 * (c - 1 - j + 1))) * X)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have hsum : 4 * (c - 1 - j + 1) + (1 + 4 * j) = n := by omega
        have hmul : ζ ^ (4 * (c - 1 - j + 1)) * ζ ^ (1 + 4 * j) = 1 := by
          rw [← pow_add, hsum, hζn]
        have h8 : 2 * (4 * (c - 1 - j + 1)) = 8 * (c - 1 - j + 1) := by ring
        rw [← h8]
        exact linFactor_neg_exp hmul
      rw [hbi, Finset.prod_mul_distrib, map_prod]
      refine congrArg (HMul.hMul _) ?_
      refine Finset.prod_bij (fun j _ => c - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨c - 1 - i, mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hX2 : ∏ i ∈ Finset.Ico k' c, (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) =
        C (∏ i ∈ Finset.Ico k' c, ζ ^ (8 * (i + 1))) *
        ∏ j ∈ range k, (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) := by
      have hbi : ∏ i ∈ Finset.Ico k' c, (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) =
          ∏ i ∈ Finset.Ico k' c, (C (ζ ^ (8 * (i + 1))) *
            (C (1 + ζ ^ (2 * (1 + 4 * (c - 1 - i)))) - C (ζ ^ (1 + 4 * (c - 1 - i))) * X)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hsum : (1 + 4 * (c - 1 - i)) + 4 * (i + 1) = n := by omega
        have hmul : ζ ^ (1 + 4 * (c - 1 - i)) * ζ ^ (4 * (i + 1)) = 1 := by
          rw [← pow_add, hsum, hζn]
        have h8 : 2 * (4 * (i + 1)) = 8 * (i + 1) := by ring
        rw [← h8]
        exact linFactor_neg_exp hmul
      rw [hbi, Finset.prod_mul_distrib, map_prod]
      refine congrArg (HMul.hMul _) ?_
      refine Finset.prod_bij (fun i _ => c - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; rw [mem_range] at hj; exact ⟨c - 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i _; rfl
    -- Pair the `qPoch` factors!
    have hP1 : qPoch ζ (ζ ^ 4) k' =
        (-1 : ℂ) ^ k' * (∏ j ∈ range k', ζ ^ (1 + 4 * j)) *
        qPoch (ζ ^ (4 * (k + 1))) (ζ ^ 4) k' := by
      unfold qPoch
      have hbi : ∏ j ∈ range k', (1 - ζ * (ζ ^ 4) ^ j) =
          ∏ j ∈ range k', ((-1 : ℂ) * ζ ^ (1 + 4 * j) * (1 - ζ ^ (4 * (c - j)))) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have h1 : ζ * (ζ ^ 4) ^ j = ζ ^ (1 + 4 * j) := by ring
        rw [h1, one_sub_neg_exp (ζ := ζ) (e₁ := 4 * (c - j)) (e₂ := 1 + 4 * j)
          (by rw [← pow_add, show 4 * (c - j) + (1 + 4 * j) = n by omega, hζn])]
        ring
      rw [hbi, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, card_range]
      refine congrArg (HMul.hMul _) ?_
      refine Finset.prod_bij (fun j _ => k' - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
      · intro t ht; rw [mem_range] at ht; exact ⟨k' - 1 - t, mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [mem_range] at hj
        congr 1
        have : 4 * (c - j) = 4 * (k + 1) + 4 * (k' - 1 - j) := by omega
        calc ζ ^ (4 * (c - j)) = ζ ^ (4 * (k + 1) + 4 * (k' - 1 - j)) := by rw [this]
          _ = ζ ^ (4 * (k + 1)) * (ζ ^ 4) ^ (k' - 1 - j) := by ring
    have hP2 : qPoch (ζ ^ (4 * (k' + 1))) (ζ ^ 4) k =
        (-1 : ℂ) ^ k * (∏ i ∈ Finset.Ico k' c, ζ ^ (4 * (i + 1))) *
        qPoch ζ (ζ ^ 4) k := by
      unfold qPoch
      have hbi : ∏ j ∈ range k, (1 - ζ ^ (4 * (k' + 1)) * (ζ ^ 4) ^ j) =
          ∏ j ∈ range k, ((-1 : ℂ) * ζ ^ (4 * (k' + j + 1)) * (1 - ζ ^ (1 + 4 * (k - 1 - j)))) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have h1 : ζ ^ (4 * (k' + 1)) * (ζ ^ 4) ^ j = ζ ^ (4 * (k' + j + 1)) := by ring
        rw [h1, one_sub_neg_exp (ζ := ζ) (e₁ := 1 + 4 * (k - 1 - j)) (e₂ := 4 * (k' + j + 1)) (by
          rw [← pow_add, show (1 + 4 * (k - 1 - j)) + 4 * (k' + j + 1) = n by omega, hζn])]
        ring
      rw [hbi, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, card_range]
      congr 1
      · refine congrArg (HMul.hMul _) ?_
        refine Finset.prod_bij (fun j _ => k' + j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨i - k', mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      · refine Finset.prod_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
        · intro t ht; rw [mem_range] at ht; exact ⟨k - 1 - t, mem_range.mpr (by omega), by omega⟩
        · intro j _; congr 1; ring
    have hqi : qInt ζ (8 * k' + 1) = -(ζ ^ (8 * k + 1))⁻¹ * qInt ζ (8 * k + 1) := by
      refine qInt_pair_neg hn0 hζn hζ1 ⟨2, by omega⟩
    -- Combine all `ζ`-powers!
    have hζ_comb :
        (∏ j ∈ range k', ζ ^ (1 + 4 * j)) * (∏ j ∈ range k', ζ ^ (2 * (1 + 4 * j))) *
        ((∏ i ∈ Finset.Ico k' c, ζ ^ (4 * (i + 1))) * (∏ i ∈ Finset.Ico k' c, ζ ^ (8 * (i + 1)))) *
        (ζ ^ (8 * k + 1))⁻¹ * ζ ^ (2 * k' * k' + k') = ζ ^ (2 * k * k + k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have h1 : ∏ j ∈ range k', (ζ ^ (1 + 4 * j) * ζ ^ (2 * (1 + 4 * j))) =
          ζ ^ (∑ j ∈ range k', (3 + 12 * j)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add]; congr 1; ring
      have h2 : ∏ i ∈ Finset.Ico k' c, (ζ ^ (4 * (i + 1)) * ζ ^ (8 * (i + 1))) =
          ζ ^ (∑ i ∈ Finset.Ico k' c, (12 * (i + 1))) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]; congr 1; ring
      have hs1 : ∑ j ∈ range k', (3 + 12 * j) = 3 * k' + 6 * (k' * (k' - 1)) := by
        induction k' with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          cases m with
          | zero => simp
          | succ t => simp only [Nat.add_sub_cancel]; ring
      have hs2 : ∑ i ∈ Finset.Ico k' c, (12 * (i + 1)) = 6 * c * (c + 1) - 6 * k' * (k' + 1) := by
        have hfull : ∀ m, ∑ i ∈ range m, (12 * (i + 1)) = 6 * m * (m + 1) := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        have hadd := Finset.sum_Ico_consecutive (f := fun i => 12 * (i + 1))
          (Nat.zero_le k') (by omega : k' ≤ c)
        simp only [Nat.Ico_zero_eq_range, hfull] at hadd
        omega
      rw [h1, h2, hs1, hs2]
      apply mul_right_cancel₀ (pow_ne_zero (8 * k + 1) hζ_ne)
      have hcancel : ∀ (A B : ℂ), B ≠ 0 → A * B⁻¹ * B = A := by
        intro A B hB; rw [mul_assoc, inv_mul_cancel₀ hB, mul_one]
      rw [show ζ ^ (3 * k' + 6 * (k' * (k' - 1))) * ζ ^ (6 * c * (c + 1) - 6 * k' * (k' + 1)) *
          (ζ ^ (8 * k + 1))⁻¹ * ζ ^ (2 * k' * k' + k') * ζ ^ (8 * k + 1) =
          (ζ ^ (3 * k' + 6 * (k' * (k' - 1))) * ζ ^ (6 * c * (c + 1) - 6 * k' * (k' + 1)) *
            ζ ^ (2 * k' * k' + k')) * (ζ ^ (8 * k + 1))⁻¹ * ζ ^ (8 * k + 1) by ring]
      rw [hcancel _ _ (pow_ne_zero _ hζ_ne)]
      rw [← pow_add, ← pow_add, ← pow_add]
      have hexp : 3 * k' + 6 * (k' * (k' - 1)) + (6 * c * (c + 1) - 6 * k' * (k' + 1)) +
          (2 * k' * k' + k') = (2 * k * k + k + (8 * k + 1)) + n * (2 * c - 1 - k) := by
        have hc1 : 1 ≤ c := by omega
        have hle1 : 6 * k' * (k' + 1) ≤ 6 * c * (c + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) (by omega)
        have h2c1 : 1 ≤ 2 * c := by omega
        have h2ck : k ≤ 2 * c - 1 := by omega
        have hn_z : (n : ℤ) = 4 * (c : ℤ) + 1 := by omega
        rcases Nat.eq_zero_or_pos k' with hk'0 | hk'pos
        · have hkc : k = c := by omega
          rw [hk'0, hkc]
          have h0le : 0 ≤ 6 * c * (c + 1) := Nat.zero_le _
          have h2cc : c ≤ 2 * c - 1 := by omega
          zify [h0le, h2c1, h2cc]
          rw [hn_z]; ring
        · have hle_k' : 1 ≤ k' := hk'pos
          have hk'_z : (k' : ℤ) = (c : ℤ) - k := by omega
          zify [hle1, h2c1, h2ck, hle_k']
          rw [hn_z, hk'_z]; ring
      rw [hexp, pow_add, pow_mul, hζn, one_pow, mul_one]
    have hsign : (-1 : ℂ) ^ k' * (-1 : ℂ) ^ k' * (-1 : ℂ) ^ k = (-1 : ℂ) ^ k := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hX1, hX2, hP1, hP2, hqi]
    generalize ∏ j ∈ range k, (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) = PX1
    generalize ∏ i ∈ Finset.Ico k c, (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) = PX2
    rw [show C ((-1 : ℂ) ^ k' * (-(ζ ^ (8 * k + 1))⁻¹ * qInt ζ (8 * k + 1)) *
        ((-1) ^ k' * (∏ j ∈ range k', ζ ^ (1 + 4 * j)) * qPoch (ζ ^ (4 * (k + 1))) (ζ ^ 4) k') *
        ((-1) ^ k * (∏ i ∈ Finset.Ico k' c, ζ ^ (4 * (i + 1))) * qPoch ζ (ζ ^ 4) k) *
        qPoch (ζ ^ (4 * (c + 1))) (ζ ^ 4) (n - 1 - c) * ζ ^ (2 * k' * k' + k')) *
        (C (∏ j ∈ range k', ζ ^ (2 * (1 + 4 * j))) * PX2 *
          (C (∏ i ∈ Finset.Ico k' c, ζ ^ (8 * (i + 1))) * PX1)) =
        -C (((-1 : ℂ) ^ k' * (-1) ^ k' * (-1) ^ k) * qInt ζ (8 * k + 1) * qPoch ζ (ζ ^ 4) k *
          qPoch (ζ ^ (4 * (k + 1))) (ζ ^ 4) k' * qPoch (ζ ^ (4 * (c + 1))) (ζ ^ 4) (n - 1 - c) *
          ((∏ j ∈ range k', ζ ^ (1 + 4 * j)) * (∏ j ∈ range k', ζ ^ (2 * (1 + 4 * j))) *
          ((∏ i ∈ Finset.Ico k' c, ζ ^ (4 * (i + 1))) * (∏ i ∈ Finset.Ico k' c, ζ ^ (8 * (i + 1)))) *
          (ζ ^ (8 * k + 1))⁻¹ * ζ ^ (2 * k' * k' + k'))) * (PX1 * PX2) by
      simp only [C_mul, C_neg]; ring]
    rw [hsign, hζ_comb]
    ring
  have hrev : ∑ k ∈ range (c + 1), f k = ∑ k ∈ range (c + 1), f (c - k) := by
    refine Finset.sum_bij (fun k _ => c - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_range] at hk₁ hk₂; omega
    · intro k hk; rw [mem_range] at hk; exact ⟨c - k, mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [mem_range] at hk; congr 1; omega
  have hsum_neg : ∑ k ∈ range (c + 1), f k = -(∑ k ∈ range (c + 1), f k) := by
    calc ∑ k ∈ range (c + 1), f k = ∑ k ∈ range (c + 1), f (c - k) := hrev
      _ = ∑ k ∈ range (c + 1), (-f k) := Finset.sum_congr rfl hpair
      _ = -(∑ k ∈ range (c + 1), f k) := Finset.sum_neg_distrib (f := f)
  have h2 : (2 : Polynomial ℂ) * ∑ k ∈ range (c + 1), f k = 0 := by
    have := add_eq_zero_iff_eq_neg.mpr hsum_neg
    rw [← two_mul] at this
    exact this
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Splitting `tailD n k` at an intermediate index `c` with `k ≤ c ≤ n - 1`. -/
lemma tailD_split {n k c : ℕ} (hk : k ≤ c) (hc : c ≤ n - 1) :
    (∏ i ∈ Finset.Ico k c,
      (C (1 + (X : Polynomial ℚ) ^ (8 * (i + 1))) - C ((X : Polynomial ℚ) ^ (4 * (i + 1))) * X)) *
    tailD n c = tailD n k := by
  unfold tailD
  exact Finset.prod_Ico_consecutive _ hk hc

/-- `evalAtQ ζ (N_R n) = 0` for `n > 1`, `n % 4 = 1`. -/
theorem evalAtQ_N_R_eq_zero {n : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1) :
    evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) (N_R n) = 0 := by
  have hn0 : 0 < n := by omega
  have hhead0 := evalAtQ_N_R_head_small_eq_zero hn1 hn4
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0.ne'
  generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hprim hhead0 ⊢
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  set c : ℕ := (n - 1) / 4
  unfold N_R
  rw [evalAtQ_sum]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : c + 1 ≤ n))]
  · have hfac : ∑ k ∈ range (c + 1), evalAtQ ζ (termNR n k) =
        evalAtQ ζ (N_R_head_small n) * evalAtQ ζ (tailD n c) := by
      unfold N_R_head_small
      dsimp only
      rw [evalAtQ_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hk)
      unfold termNR
      rw [← tailD_split hk_le (by omega : c ≤ n - 1), ← mul_assoc, evalAtQ_mul]
    rw [hfac, hhead0, zero_mul]
  · intro k hk hnk
    have hk_gt : c < k := by rw [mem_range] at hk hnk; omega
    unfold termNR
    rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C]
    have h0 : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 4) k) = 0 := by
      have : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 4) k) = qPoch ζ (ζ ^ 4) k := by
        unfold qPoch; simp
      rw [this]
      refine qPoch_eq_zero_of_exists ⟨c, hk_gt, ?_⟩
      calc ζ * (ζ ^ 4) ^ c = ζ ^ (4 * c + 1) := by ring
        _ = ζ ^ n := by rw [show 4 * c + 1 = n by omega]
        _ = 1 := hζn
    simp [h0]

/-- **Coalescing roots lemma (purely algebraic):**
If `G : Polynomial (Polynomial ℚ)` vanishes in `RatFunc ℚ` at two distinct Laurent roots
`r₁ = q^a + q^(-a)` and `r₂ = q^b + q^(-b)` (`a ≠ b`), both of which evaluate to `x₀` at `q = ζ`
(a primitive `n`-th root of unity), then `(X - C x₀)^2 ∣ evalAtQ ζ G`. -/
lemma coalescing_roots_sq_dvd {n a b : ℕ} (hn0 : 0 < n) (hab : a ≠ b)
    (G : Polynomial (Polynomial ℚ))
    (h1 : G.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ))
      ((RatFunc.X : RatFunc ℚ) ^ a + ((RatFunc.X : RatFunc ℚ) ^ a)⁻¹) = 0)
    (h2 : G.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ))
      ((RatFunc.X : RatFunc ℚ) ^ b + ((RatFunc.X : RatFunc ℚ) ^ b)⁻¹) = 0)
    {x₀ : ℂ}
    (hx1 : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ a +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ a)⁻¹ = x₀)
    (hx2 : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ b +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ b)⁻¹ = x₀) :
    (X - C x₀) ^ 2 ∣ evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) G := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  set q : RatFunc ℚ := RatFunc.X
  have hq_ne : q ≠ 0 := RatFunc.X_ne_zero
  have hq_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) X = q := RatFunc.algebraMap_X
  set r₁ : RatFunc ℚ := q ^ a + (q ^ a)⁻¹
  set r₂ : RatFunc ℚ := q ^ b + (q ^ b)⁻¹
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    have hdiff : (q ^ a - q ^ b) * (q ^ (a + b) - 1) = 0 := by
      have ha_ne : q ^ a ≠ 0 := pow_ne_zero a hq_ne
      have hb_ne : q ^ b ≠ 0 := pow_ne_zero b hq_ne
      have h0 : r₁ - r₂ = 0 := sub_eq_zero.mpr heq
      dsimp only [r₁, r₂] at h0
      have hmul : (r₁ - r₂) * (q ^ a * q ^ b) = 0 := by rw [h0, zero_mul]
      dsimp only [r₁, r₂] at hmul
      have : (q ^ a + (q ^ a)⁻¹ - (q ^ b + (q ^ b)⁻¹)) * (q ^ a * q ^ b) =
          (q ^ a - q ^ b) * (q ^ (a + b) - 1) := by
        field_simp [ha_ne, hb_ne]
        rw [pow_add]; ring
      rw [← this]; exact hmul
    rcases mul_eq_zero.mp hdiff with h_ab | h_1
    · have hpow : (1 : RatFunc ℚ) - q ^ ((a : ℤ) - (b : ℤ)) = 0 := by
        have hb_ne : q ^ b ≠ 0 := pow_ne_zero b hq_ne
        have heq_ab : q ^ a = q ^ b := sub_eq_zero.mp h_ab
        rw [zpow_sub₀ hq_ne, zpow_natCast, zpow_natCast, heq_ab, div_self hb_ne, sub_self]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega) hpow
    · have hpos : 0 < a + b := by omega
      have hpow : (1 : RatFunc ℚ) - q ^ ((a + b : ℕ) : ℤ) = 0 := by
        have heq1 : q ^ (a + b) = 1 := sub_eq_zero.mp h_1
        rw [zpow_natCast, heq1, sub_self]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega) hpow
  set d : ℕ := G.natDegree
  -- Part 1: `(evalAtQ ζ G).eval x₀ = 0` by clearing `q^(a * d)` in `h1`!
  have heval0 : (evalAtQ ζ G).eval x₀ = 0 := by
    have hsum_rf : ∑ i ∈ range (d + 1),
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) * r₁ ^ i = 0 := by
      rw [← h1, Polynomial.eval₂_eq_sum_range]
    have hpoly_zero : ∑ i ∈ range (d + 1),
        G.coeff i * (X : Polynomial ℚ) ^ (a * (d - i)) * (X ^ (2 * a) + 1) ^ i = 0 := by
      apply IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
      rw [map_zero, map_sum]
      have hmul : (∑ i ∈ range (d + 1),
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) * r₁ ^ i) * q ^ (a * d) = 0 := by
        rw [hsum_rf, zero_mul]
      rw [← hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [map_mul, map_pow, map_add, map_one, hq_map]
      have hr1 : (q ^ (2 * a) + 1) = r₁ * q ^ a := by
        dsimp only [r₁]; field_simp [pow_ne_zero a hq_ne]; ring
      rw [hr1, mul_pow, ← pow_mul]
      have hexp : a * (d - i) + a * i = a * d := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      have hqpow : q ^ (a * (d - i)) * q ^ (a * i) = q ^ (a * d) := by
        rw [← pow_add, hexp]
      rw [← hqpow]; ring
    have haeval := congr_arg (aeval ζ) hpoly_zero
    rw [map_zero, map_sum] at haeval
    have hmul_ζ : (evalAtQ ζ G).eval x₀ * ζ ^ (a * d) = 0 := by
      have hdeg_map : (evalAtQ ζ G).natDegree ≤ d := Polynomial.natDegree_map_le
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map),
        Finset.sum_mul, ← haeval]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [coeff_evalAtQ, map_mul, map_pow, map_add, map_one, aeval_X]
      have hx1' : ζ ^ (2 * a) + 1 = x₀ * ζ ^ a := by
        rw [← hx1]; field_simp [pow_ne_zero a hζ_ne]; ring
      rw [hx1', mul_pow, ← pow_mul]
      have hexp : a * (d - i) + a * i = a * d := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      have hζpow : ζ ^ (a * (d - i)) * ζ ^ (a * i) = ζ ^ (a * d) := by
        rw [← pow_add, hexp]
      rw [← hζpow]; ring
    exact (mul_eq_zero.mp hmul_ζ).resolve_right (pow_ne_zero _ hζ_ne)
  -- Part 2: `(evalAtQ ζ G).derivative.eval x₀ = 0` by dividing `G(r₁) - G(r₂)` by `r₁ - r₂`!
  have hderiv0 : (evalAtQ ζ G).derivative.eval x₀ = 0 := by
    have hdiff_rf : ∑ i ∈ range (d + 1),
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) *
          ∑ t ∈ range i, r₁ ^ t * r₂ ^ (i - 1 - t) = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hr_ne)
      rw [zero_mul, Finset.sum_mul]
      have htel : ∀ i, (∑ t ∈ range i, r₁ ^ t * r₂ ^ (i - 1 - t)) * (r₁ - r₂) = r₁ ^ i - r₂ ^ i := by
        intro i
        cases i with
        | zero => simp
        | succ m =>
          have h := geom_sum₂_mul r₁ r₂ (m + 1)
          simpa only [Nat.add_sub_cancel] using h
      have hrewrite : ∑ i ∈ range (d + 1),
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) *
            (∑ t ∈ range i, r₁ ^ t * r₂ ^ (i - 1 - t)) * (r₁ - r₂) =
          (∑ i ∈ range (d + 1), algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) * r₁ ^ i) -
          (∑ i ∈ range (d + 1), algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) * r₂ ^ i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, htel i, mul_sub]
      rw [hrewrite, ← Polynomial.eval₂_eq_sum_range, ← Polynomial.eval₂_eq_sum_range,
        h1, h2, sub_self]
    have hpoly_zero : ∑ i ∈ range (d + 1),
        G.coeff i * ∑ t ∈ range i,
          (X : Polynomial ℚ) ^ (a * (d - t) + b * (d - (i - 1 - t))) *
          (X ^ (2 * a) + 1) ^ t * (X ^ (2 * b) + 1) ^ (i - 1 - t) = 0 := by
      apply IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
      rw [map_zero, map_sum]
      have hmul : (∑ i ∈ range (d + 1),
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) *
            ∑ t ∈ range i, r₁ ^ t * r₂ ^ (i - 1 - t)) * (q ^ (a * d) * q ^ (b * d)) = 0 := by
        rw [hdiff_rf, zero_mul]
      rw [← hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [map_mul, map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [mem_range] at ht
      simp only [map_mul, map_pow, map_add, map_one, hq_map]
      have hr1 : q ^ (2 * a) + 1 = r₁ * q ^ a := by
        dsimp only [r₁]; field_simp [pow_ne_zero a hq_ne]; ring
      have hr2 : q ^ (2 * b) + 1 = r₂ * q ^ b := by
        dsimp only [r₂]; field_simp [pow_ne_zero b hq_ne]; ring
      rw [hr1, hr2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
      have hpa : q ^ (a * (d - t)) * q ^ (a * t) = q ^ (a * d) := by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega)]
      have hpb : q ^ (b * (d - (i - 1 - t))) * q ^ (b * (i - 1 - t)) = q ^ (b * d) := by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega)]
      rw [← hpa, ← hpb]; ring
    have haeval := congr_arg (aeval ζ) hpoly_zero
    rw [map_zero, map_sum] at haeval
    have hmul_ζ : (evalAtQ ζ G).derivative.eval x₀ * (ζ ^ (a * d) * ζ ^ (b * d)) = 0 := by
      have hdeg_map : (evalAtQ ζ G).natDegree ≤ d := Polynomial.natDegree_map_le
      have hdeg_le : (evalAtQ ζ G).derivative.natDegree ≤ d :=
        ((Polynomial.natDegree_derivative_le (p := evalAtQ ζ G)).trans (Nat.sub_le _ _)).trans hdeg_map
      have hder_sum : (evalAtQ ζ G).derivative.eval x₀ =
          ∑ i ∈ range (d + 1), aeval ζ (G.coeff i) * ((i : ℂ) * x₀ ^ (i - 1)) := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
        have h1' : ∑ i ∈ range (d + 1), (evalAtQ ζ G).derivative.coeff i * x₀ ^ i =
            ∑ i ∈ range (d + 1), aeval ζ (G.coeff (i + 1)) * ((i + 1 : ℕ) : ℂ) * x₀ ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_derivative, coeff_evalAtQ]; push_cast; ring
        rw [h1', Finset.sum_range_succ _ d]
        have hd1 : G.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d)
        rw [hd1, map_zero, zero_mul, zero_mul, add_zero]
        conv_rhs => rw [Finset.sum_range_succ' _ d]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => by simp only [Nat.add_sub_cancel]; ring
      rw [hder_sum, Finset.sum_mul, ← haeval]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [map_mul, map_sum, mul_assoc, Finset.mul_sum]
      congr 1
      have hsum_t : ∑ t ∈ range i,
          aeval ζ ((X : Polynomial ℚ) ^ (a * (d - t) + b * (d - (i - 1 - t))) *
            (X ^ (2 * a) + 1) ^ t * (X ^ (2 * b) + 1) ^ (i - 1 - t)) =
          (i : ℂ) * x₀ ^ (i - 1) * (ζ ^ (a * d) * ζ ^ (b * d)) := by
        have hconst : ∀ t ∈ range i,
            aeval ζ ((X : Polynomial ℚ) ^ (a * (d - t) + b * (d - (i - 1 - t))) *
              (X ^ (2 * a) + 1) ^ t * (X ^ (2 * b) + 1) ^ (i - 1 - t)) =
            x₀ ^ (i - 1) * (ζ ^ (a * d) * ζ ^ (b * d)) := by
          intro t ht
          rw [mem_range] at ht
          simp only [map_mul, map_pow, map_add, map_one, aeval_X]
          have hx1' : ζ ^ (2 * a) + 1 = x₀ * ζ ^ a := by
            rw [← hx1]; field_simp [pow_ne_zero a hζ_ne]; ring
          have hx2' : ζ ^ (2 * b) + 1 = x₀ * ζ ^ b := by
            rw [← hx2]; field_simp [pow_ne_zero b hζ_ne]; ring
          rw [hx1', hx2', mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
          have hpa : ζ ^ (a * (d - t)) * ζ ^ (a * t) = ζ ^ (a * d) := by
            rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega)]
          have hpb : ζ ^ (b * (d - (i - 1 - t))) * ζ ^ (b * (i - 1 - t)) = ζ ^ (b * d) := by
            rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega)]
          have hpx : x₀ ^ t * x₀ ^ (i - 1 - t) = x₀ ^ (i - 1) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          calc ζ ^ (a * (d - t)) * ζ ^ (b * (d - (i - 1 - t))) * (x₀ ^ t * ζ ^ (a * t)) *
                (x₀ ^ (i - 1 - t) * ζ ^ (b * (i - 1 - t)))
              = (x₀ ^ t * x₀ ^ (i - 1 - t)) *
                ((ζ ^ (a * (d - t)) * ζ ^ (a * t)) * (ζ ^ (b * (d - (i - 1 - t))) * ζ ^ (b * (i - 1 - t)))) := by ring
            _ = x₀ ^ (i - 1) * (ζ ^ (a * d) * ζ ^ (b * d)) := by rw [hpx, hpa, hpb]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_range, nsmul_eq_mul]
        ring
      rw [← hsum_t, Finset.mul_sum]
    exact (mul_eq_zero.mp hmul_ζ).resolve_right (mul_ne_zero (pow_ne_zero _ hζ_ne) (pow_ne_zero _ hζ_ne))
  exact X_sub_C_sq_dvd_of_eval_and_deriv heval0 hderiv0

/-- Simple root specialization of `coalescing_roots_sq_dvd`: if `G(q^a + q^(-a)) = 0` in `RatFunc ℚ`
and `ζ^a + (ζ^a)⁻¹ = x₀`, then `(X - C x₀) ∣ evalAtQ ζ G`. -/
lemma single_root_dvd {n a : ℕ} (hn0 : 0 < n) (G : Polynomial (Polynomial ℚ))
    (h1 : G.eval₂ (algebraMap (Polynomial ℚ) (RatFunc ℚ))
      ((RatFunc.X : RatFunc ℚ) ^ a + ((RatFunc.X : RatFunc ℚ) ^ a)⁻¹) = 0)
    {x₀ : ℂ}
    (hx1 : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ a +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ a)⁻¹ = x₀) :
    (X - C x₀) ∣ evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) G := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  set q : RatFunc ℚ := RatFunc.X
  have hq_ne : q ≠ 0 := RatFunc.X_ne_zero
  have hq_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) X = q := RatFunc.algebraMap_X
  set r₁ : RatFunc ℚ := q ^ a + (q ^ a)⁻¹
  set d : ℕ := G.natDegree
  refine Polynomial.dvd_iff_isRoot.mpr ?_
  have hsum_rf : ∑ i ∈ range (d + 1),
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) * r₁ ^ i = 0 := by
    rw [← h1, Polynomial.eval₂_eq_sum_range]
  have hpoly_zero : ∑ i ∈ range (d + 1),
      G.coeff i * (X : Polynomial ℚ) ^ (a * (d - i)) * (X ^ (2 * a) + 1) ^ i = 0 := by
    apply IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
    rw [map_zero, map_sum]
    have hmul : (∑ i ∈ range (d + 1),
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (G.coeff i) * r₁ ^ i) * q ^ (a * d) = 0 := by
      rw [hsum_rf, zero_mul]
    rw [← hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [map_mul, map_pow, map_add, map_one, hq_map]
    have hr1 : q ^ (2 * a) + 1 = r₁ * q ^ a := by
      dsimp only [r₁]; field_simp [pow_ne_zero a hq_ne]; ring
    rw [hr1, mul_pow, ← pow_mul]
    have hqpow : q ^ (a * (d - i)) * q ^ (a * i) = q ^ (a * d) := by
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega)]
    rw [← hqpow]; ring
  have haeval := congr_arg (aeval ζ) hpoly_zero
  rw [map_zero, map_sum] at haeval
  have hmul_ζ : (evalAtQ ζ G).eval x₀ * ζ ^ (a * d) = 0 := by
    have hdeg_map : (evalAtQ ζ G).natDegree ≤ d := Polynomial.natDegree_map_le
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map),
      Finset.sum_mul, ← haeval]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [coeff_evalAtQ, map_mul, map_pow, map_add, map_one, aeval_X]
    have hx1' : ζ ^ (2 * a) + 1 = x₀ * ζ ^ a := by
      rw [← hx1]; field_simp [pow_ne_zero a hζ_ne]; ring
    rw [hx1', mul_pow, ← pow_mul]
    have hζpow : ζ ^ (a * (d - i)) * ζ ^ (a * i) = ζ ^ (a * d) := by
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega)]
    rw [← hζpow]; ring
  exact (mul_eq_zero.mp hmul_ζ).resolve_right (pow_ne_zero _ hζ_ne)

/-- Pairwise distinctness of `x_j = ζ^(4*j) + (ζ^(4*j))⁻¹` for `0 ≤ j ≤ (n - 1) / 2`
when `n` is odd (`gcd(4, n) = 1`). Note `j = 0` gives `x_0 = 2`. -/
lemma zeta_four_add_inv_inj {n : ℕ} (hn1 : 1 < n) (hn_odd : n % 2 = 1)
    {j₁ j₂ : ℕ} (h1 : j₁ ≤ (n - 1) / 2) (h2 : j₂ ≤ (n - 1) / 2)
    (heq : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j₁) +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j₁))⁻¹ =
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j₂) +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j₂))⁻¹) : j₁ = j₂ := by
  have hn0 : 0 < n := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  have hcop4 : Nat.Coprime 4 n := by
    have : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr hn_odd)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using this.pow_left 2
  have hprod : (ζ ^ (4 * j₁) - ζ ^ (4 * j₂)) * (ζ ^ (4 * j₁ + 4 * j₂) - 1) = 0 := by
    have ha : ζ ^ (4 * j₁) ≠ 0 := pow_ne_zero _ hζ_ne
    have hb : ζ ^ (4 * j₂) ≠ 0 := pow_ne_zero _ hζ_ne
    have h0 : (ζ ^ (4 * j₁) + (ζ ^ (4 * j₁))⁻¹ - (ζ ^ (4 * j₂) + (ζ ^ (4 * j₂))⁻¹)) *
        (ζ ^ (4 * j₁) * ζ ^ (4 * j₂)) = 0 := by rw [heq, sub_self, zero_mul]
    have halg : (ζ ^ (4 * j₁) + (ζ ^ (4 * j₁))⁻¹ - (ζ ^ (4 * j₂) + (ζ ^ (4 * j₂))⁻¹)) *
        (ζ ^ (4 * j₁) * ζ ^ (4 * j₂)) =
        (ζ ^ (4 * j₁) - ζ ^ (4 * j₂)) * (ζ ^ (4 * j₁ + 4 * j₂) - 1) := by
      field_simp [ha, hb]; rw [pow_add]; ring
    rw [← halg]; exact h0
  rcases mul_eq_zero.mp hprod with h_eq | h_sum
  · have hpow : ζ ^ (4 * j₁) = ζ ^ (4 * j₂) := sub_eq_zero.mp h_eq
    rcases le_total j₁ j₂ with hle | hle
    · have h1 : ζ ^ (4 * (j₂ - j₁)) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (4 * j₁) hζ_ne)
        rw [mul_one, ← pow_add, show 4 * j₁ + 4 * (j₂ - j₁) = 4 * j₂ by omega, hpow]
      have hdvd : n ∣ 4 * (j₂ - j₁) := hprim.dvd_of_pow_eq_one _ h1
      have hdvd' : n ∣ j₂ - j₁ := hcop4.symm.dvd_of_dvd_mul_left hdvd
      rcases hdvd' with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra htne
        have hnt : n ≤ n * t := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero htne)
        omega
      subst ht0; omega
    · have h1 : ζ ^ (4 * (j₁ - j₂)) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (4 * j₂) hζ_ne)
        rw [mul_one, ← pow_add, show 4 * j₂ + 4 * (j₁ - j₂) = 4 * j₁ by omega, ← hpow]
      have hdvd : n ∣ 4 * (j₁ - j₂) := hprim.dvd_of_pow_eq_one _ h1
      have hdvd' : n ∣ j₁ - j₂ := hcop4.symm.dvd_of_dvd_mul_left hdvd
      rcases hdvd' with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra htne
        have hnt : n ≤ n * t := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero htne)
        omega
      subst ht0; omega
  · have hpow : ζ ^ (4 * (j₁ + j₂)) = 1 := by
      rw [mul_add]; exact sub_eq_zero.mp h_sum
    have hdvd : n ∣ 4 * (j₁ + j₂) := hprim.dvd_of_pow_eq_one _ hpow
    have hdvd' : n ∣ j₁ + j₂ := hcop4.symm.dvd_of_dvd_mul_left hdvd
    rcases hdvd' with ⟨t, ht⟩
    have ht0 : t = 0 := by
      by_contra htne
      have hnt : n ≤ n * t := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero htne)
      omega
    subst ht0; omega

/-- Root-counting zero criterion in `Polynomial ℂ`:
if `f.natDegree ≤ n - 1`, `(X - C 2) ∣ f`, and `(X - C (ζ^(4*j) + (ζ^(4*j))⁻¹))^2 ∣ f`
for all `1 ≤ j ≤ (n - 1) / 2` (with `n > 1` odd), then `f = 0`. -/
lemma eq_zero_of_root_count {n : ℕ} (hn1 : 1 < n) (hn_odd : n % 2 = 1)
    (f : Polynomial ℂ) (hdeg : f.natDegree ≤ n - 1)
    (h2 : (X - C (2 : ℂ)) ∣ f)
    (hj : ∀ j ∈ Finset.Icc 1 ((n - 1) / 2),
      (X - C ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j) +
        ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j))⁻¹)) ^ 2 ∣ f) :
    f = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  set M : ℕ := (n - 1) / 2
  set xj : ℕ → ℂ := fun j => ζ ^ (4 * j) + (ζ ^ (4 * j))⁻¹
  have hx0 : xj 0 = 2 := by simp [xj]; norm_num
  set P : Polynomial ℂ :=
    (X - C (2 : ℂ)) * ∏ j ∈ Finset.Icc 1 M, (X - C (xj j)) ^ 2
  -- Show `P ∣ f` by pairwise coprimality of the linear/quadratic factors!
  have hcop_pair : ∀ {a b : ℂ}, a ≠ b → IsCoprime (X - C a) (X - C b) := by
    intro a b hab
    refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
        = C ((b - a)⁻¹ * (b - a)) := by simp only [C_mul, C_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]
  have hprod_dvd : (∏ j ∈ Finset.Icc 1 M, (X - C (xj j)) ^ 2) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ hj
    intro j₁ hj₁ j₂ hj₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have hx_ne : xj j₁ ≠ xj j₂ := fun heq =>
      hne (zeta_four_add_inv_inj hn1 hn_odd hj₁.2 hj₂.2 heq)
    exact ((hcop_pair hx_ne).pow_left).pow_right
  have hcop2 : IsCoprime (X - C (2 : ℂ)) (∏ j ∈ Finset.Icc 1 M, (X - C (xj j)) ^ 2) := by
    refine IsCoprime.prod_right fun j hj' => ?_
    rw [Finset.mem_Icc] at hj'
    have hx_ne : (2 : ℂ) ≠ xj j := by
      rw [← hx0]
      exact fun heq => by
        have := zeta_four_add_inv_inj hn1 hn_odd (Nat.zero_le M) hj'.2 heq
        omega
    exact (hcop_pair hx_ne).pow_right
  have hP_dvd : P ∣ f := hcop2.mul_dvd h2 hprod_dvd
  -- Compute `P.natDegree = 1 + 2 * M = n`!
  have h2M1 : 1 + M * 2 = n := by omega
  have hP_deg : P.natDegree = n := by
    dsimp only [P]
    rw [Polynomial.natDegree_mul (monic_X_sub_C 2).ne_zero
      (Polynomial.monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C (xj j)).pow 2).ne_zero,
      natDegree_X_sub_C, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (monic_X_sub_C (xj j)).pow 2)]
    simp only [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    exact h2M1
  by_contra hf_ne
  have hle : P.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hP_dvd hf_ne
  omega

/-- Every linear factor `1 + ζ^(2*e) - ζ^e * X` vanishes at `x = ζ^e + (ζ^e)⁻¹`. -/
lemma X_sub_C_dvd_linFactor {ζ : ℂ} (hζ : ζ ≠ 0) (e : ℕ) :
    (X - C (ζ ^ e + (ζ ^ e)⁻¹)) ∣ (C (1 + ζ ^ (2 * e)) - C (ζ ^ e) * X) := by
  refine Polynomial.dvd_iff_isRoot.mpr ?_
  simp only [Polynomial.IsRoot.def, eval_sub, eval_C, eval_mul, eval_X]
  field_simp [pow_ne_zero e hζ]; ring

/-- `evalAtQ ζ (N_L n) = 0` for `n > 1`, `n % 4 = 1`. -/
theorem evalAtQ_N_L_eq_zero {n : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1) :
    evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) (N_L n) = 0 := by
  have hn0 : 0 < n := by omega
  have hn_odd : n % 2 = 1 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  set c : ℕ := (n - 1) / 4
  set M : ℕ := (n - 1) / 2
  have hNR0 : evalAtQ ζ (N_R n) = 0 := evalAtQ_N_R_eq_zero hn1 hn4
  have hNL_eq : evalAtQ ζ (N_L n) = evalAtQ ζ (N_poly n) := by
    unfold N_poly; rw [evalAtQ_sub, hNR0, sub_zero]
  refine eq_zero_of_root_count hn1 hn_odd (evalAtQ ζ (N_L n))
    (Polynomial.natDegree_map_le.trans (natDegree_N_L_le n)) ?_ ?_
  · -- Root at `x = 2` from `eval₂_N_poly_terminating` at `m = c` (`4*c + 1 = n`)!
    rw [hNL_eq]
    refine single_root_dvd hn0 (N_poly n) (eval₂_N_poly_terminating hn1 hn4 (by omega : c ≤ M)) ?_
    rw [show 4 * c + 1 = n by omega, hζn, inv_one]; norm_num
  · intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hjc : j ≤ c
    · -- `1 ≤ j ≤ c`: coalescing roots `m₁ = c - j` and `m₂ = c + j`!
      rw [hNL_eq]
      refine coalescing_roots_sq_dvd hn0 (a := 4 * (c - j) + 1) (b := 4 * (c + j) + 1)
        (by omega) (N_poly n)
        (eval₂_N_poly_terminating hn1 hn4 (by omega : c - j ≤ M))
        (eval₂_N_poly_terminating hn1 hn4 (by omega : c + j ≤ M)) ?_ ?_
      · have hpow : ζ ^ (4 * (c - j) + 1) = (ζ ^ (4 * j))⁻¹ := by
          apply mul_right_cancel₀ (pow_ne_zero (4 * j) hζ_ne)
          rw [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), ← pow_add,
            show 4 * (c - j) + 1 + 4 * j = n by omega, hζn]
        rw [hpow, inv_inv, add_comm]
      · have hpow : ζ ^ (4 * (c + j) + 1) = ζ ^ (4 * j) := by
          rw [show 4 * (c + j) + 1 = n + 4 * j by omega, pow_add, hζn, one_mul]
        rw [hpow]
    · -- `c < j ≤ M`: every term `termNL n k` is divisible by `(X - C x_j)^2`!
      have hterm_dvd : ∀ (ζ' : ℂ), IsPrimitiveRoot ζ' n → ∀ k ∈ range n,
          (X - C (ζ' ^ (4 * j) + (ζ' ^ (4 * j))⁻¹)) ^ 2 ∣ evalAtQ ζ' (termNL n k) := by
        intro ζ' hprim' k hk
        have hζn' : ζ' ^ n = 1 := hprim'.pow_eq_one
        have hζ_ne' : ζ' ≠ 0 := hprim'.ne_zero hn0.ne'
        have hk_lt : k < n := mem_range.mp hk
        by_cases hkM : k ≤ M
        · unfold termNL
          rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_symPoch, evalAtQ_tailD]
          have h_nj : n - j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
          have hfac_nj : (X - C (ζ' ^ (4 * j) + (ζ' ^ (4 * j))⁻¹)) ∣
              (C (1 + ζ' ^ (8 * (n - j - 1 + 1))) - C (ζ' ^ (4 * (n - j - 1 + 1))) * X) := by
            have hpow : ζ' ^ (4 * (n - j - 1 + 1)) = (ζ' ^ (4 * j))⁻¹ := by
              apply mul_right_cancel₀ (pow_ne_zero (4 * j) hζ_ne')
              rw [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne'), ← pow_add,
                show 4 * (n - j - 1 + 1) + 4 * j = 4 * n by omega,
                mul_comm 4 n, pow_mul, hζn', one_pow]
            have h8 : ζ' ^ (8 * (n - j - 1 + 1)) = ζ' ^ (2 * (4 * (n - j - 1 + 1))) := by ring
            rw [h8, show ζ' ^ (4 * j) + (ζ' ^ (4 * j))⁻¹ =
                ζ' ^ (4 * (n - j - 1 + 1)) + (ζ' ^ (4 * (n - j - 1 + 1)))⁻¹ by
              rw [hpow, inv_inv, add_comm]]
            exact X_sub_C_dvd_linFactor hζ_ne' _
          set fD : ℕ → Polynomial ℂ := fun i =>
            C (1 + ζ' ^ (8 * (i + 1))) - C (ζ' ^ (4 * (i + 1))) * X
          change (X - C (ζ' ^ (4 * j) + (ζ' ^ (4 * j))⁻¹)) ^ 2 ∣
            evalAtQ ζ' (C _) * (∏ j ∈ range k, _) * ∏ i ∈ Finset.Ico k (n - 1), fD i
          by_cases hkj : k < j
          · have h_j : j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
            have hne_idx : j - 1 ≠ n - j - 1 := by omega
            have h_j_er : j - 1 ∈ (Finset.Ico k (n - 1)).erase (n - j - 1) :=
              Finset.mem_erase.mpr ⟨hne_idx, h_j⟩
            refine dvd_mul_of_dvd_right ?_ _
            rw [← Finset.mul_prod_erase (Finset.Ico k (n - 1)) fD h_nj,
              ← Finset.mul_prod_erase ((Finset.Ico k (n - 1)).erase (n - j - 1)) fD h_j_er, sq]
            refine mul_dvd_mul hfac_nj (dvd_mul_of_dvd_left ?_ _)
            dsimp only [fD]
            have h8 : 8 * (j - 1 + 1) = 2 * (4 * j) := by omega
            have h4 : 4 * (j - 1 + 1) = 4 * j := by omega
            rw [h8, h4]
            exact X_sub_C_dvd_linFactor hζ_ne' (4 * j)
          · set t0 : ℕ := (4 * j - n - 1) / 2
            have ht0_mem : t0 ∈ range k := mem_range.mpr (by omega)
            have h12t0 : 1 + 2 * t0 = 4 * j - n := by omega
            set fS : ℕ → Polynomial ℂ := fun i =>
              C (1 + ζ' ^ (2 * (1 + 2 * i))) - C (ζ' ^ (1 + 2 * i)) * X
            rw [mul_assoc, sq]
            refine dvd_mul_of_dvd_right (mul_dvd_mul ?_ ?_) _
            · rw [← Finset.mul_prod_erase (range k) fS ht0_mem]
              refine dvd_mul_of_dvd_left ?_ _
              dsimp only [fS]
              have hpow : ζ' ^ (1 + 2 * t0) = ζ' ^ (4 * j) := by
                rw [h12t0]
                apply mul_right_cancel₀ (pow_ne_zero n hζ_ne')
                rw [← pow_add, Nat.sub_add_cancel (by omega), hζn', mul_one]
              have hpow2 : ζ' ^ (2 * (1 + 2 * t0)) = ζ' ^ (2 * (4 * j)) := by
                rw [mul_comm 2 (1 + 2 * t0), pow_mul, hpow, ← pow_mul, mul_comm]
              rw [hpow, hpow2]
              exact X_sub_C_dvd_linFactor hζ_ne' (4 * j)
            · rw [← Finset.mul_prod_erase (Finset.Ico k (n - 1)) fD h_nj]
              exact dvd_mul_of_dvd_left hfac_nj _
        · unfold termNL
          rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C]
          have h0 : aeval ζ' (qPoch (X : Polynomial ℚ) (X ^ 2) k) = 0 := by
            have : aeval ζ' (qPoch (X : Polynomial ℚ) (X ^ 2) k) = qPoch ζ' (ζ' ^ 2) k := by
              unfold qPoch; simp
            rw [this]
            refine qPoch_eq_zero_of_exists ⟨M, by omega, ?_⟩
            calc ζ' * (ζ' ^ 2) ^ M = ζ' ^ (2 * M + 1) := by ring
              _ = ζ' ^ n := by rw [show 2 * M + 1 = n by omega]
              _ = 1 := hζn'
          simp [h0]
      unfold N_L
      rw [evalAtQ_sum]
      exact Finset.dvd_sum (hterm_dvd ζ hprim)

/-- `evalAtQ ζ (N_poly n) = 0` for `n > 1`, `n % 4 = 1`. -/
theorem evalAtQ_N_poly_eq_zero {n : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1) :
    evalAtQ (Complex.exp (2 * Real.pi * Complex.I / n)) (N_poly n) = 0 := by
  unfold N_poly
  rw [evalAtQ_sub, evalAtQ_N_L_eq_zero hn1 hn4, evalAtQ_N_R_eq_zero hn1 hn4, sub_self]

end VanishingAtZeta

section RPartResidue

/-- Tail of `N_R`: sum over `k ∈ Ico ((n - 1) / 4 + 1) n`. -/
noncomputable def N_R_tail (n : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ Finset.Ico ((n - 1) / 4 + 1) n, termNR n k

/-- `derivQAt ζ (N_R_tail n) = 0` identically in `Polynomial ℂ`, by pairing `k ↔ n + (n - 1)/4 - k`. -/
lemma derivQAt_N_R_tail_eq_zero {n : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1) :
    derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) (N_R_tail n) = 0 := by
  have hn0 : 0 < n := by omega
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0.ne'
  generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hprim ⊢
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζ1 : ζ ≠ 1 := hprim.ne_one hn1
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  set c : ℕ := (n - 1) / 4
  have h4c1 : 4 * c + 1 = n := by omega
  unfold N_R_tail
  rw [derivQAt_sum]
  -- Extract the `(1 - X^n)` factor from `qPoch X (X^4) k` for each `k ∈ Ico (c + 1) n`!
  set g : ℕ → Polynomial ℂ := fun k =>
    C ((-1 : ℂ) ^ k * qInt ζ (8 * k + 1) *
      (∏ j ∈ (range k).erase c, (1 - ζ ^ (1 + 4 * j))) *
      qPoch (ζ ^ (4 * (k + 1))) (ζ ^ 4) (n - 1 - k) * ζ ^ (2 * k * k + k)) *
    (evalAtQ ζ (symPoch 1 4 k) * evalAtQ ζ (tailD n k))
  have hderiv_term : ∀ k ∈ Finset.Ico (c + 1) n,
      derivQAt ζ (termNR n k) = C (-(n : ℂ) * ζ⁻¹) * g k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hc_mem : c ∈ range k := mem_range.mpr (by omega)
    have hqp_split : qPoch (X : Polynomial ℚ) (X ^ 4) k =
        (1 - X ^ n) * ∏ j ∈ (range k).erase c, (1 - X * (X ^ 4) ^ j) := by
      unfold qPoch
      rw [← Finset.mul_prod_erase (range k) _ hc_mem]
      congr 1
      have : (X : Polynomial ℚ) * (X ^ 4) ^ c = X ^ n := by
        calc (X : Polynomial ℚ) * (X ^ 4) ^ c = X ^ (4 * c + 1) := by ring
          _ = X ^ n := by rw [h4c1]
      rw [this]
    have hterm_fac : termNR n k =
        C (1 - (X : Polynomial ℚ) ^ n) *
          (C ((-1 : Polynomial ℚ) ^ k * qInt X (8 * k + 1) *
            (∏ j ∈ (range k).erase c, (1 - X * (X ^ 4) ^ j)) *
            tailQ n k * X ^ (2 * k * k + k)) *
            (symPoch 1 4 k * tailD n k)) := by
      unfold termNR
      rw [hqp_split]
      simp only [C_mul]; ring
    rw [hterm_fac, derivQAt_mul, evalAtQ_C]
    have h1Xn0 : aeval ζ (1 - (X : Polynomial ℚ) ^ n) = 0 := by
      simp [hζn]
    have h1Xn_d : aeval ζ (derivative (1 - (X : Polynomial ℚ) ^ n)) = -(n : ℂ) * ζ⁻¹ := by
      simp only [derivative_sub, derivative_one, derivative_X_pow, zero_sub, map_neg, map_mul,
        map_natCast, map_pow, aeval_X]
      apply mul_right_cancel₀ hζ_ne
      rw [mul_assoc, inv_mul_cancel₀ hζ_ne, mul_one, ← neg_mul, mul_assoc, ← pow_succ,
        Nat.sub_add_cancel hn0, hζn, mul_one]
    rw [h1Xn0, map_zero, zero_mul, add_zero, derivQAt_C, h1Xn_d, evalAtQ_mul, evalAtQ_C, evalAtQ_mul]
    congr 1
    dsimp only [g]
    congr 1
    congr 1
    simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, aeval_X]
    have hqi : aeval ζ (qInt (X : Polynomial ℚ) (8 * k + 1)) = qInt ζ (8 * k + 1) := by
      unfold qInt; simp
    have htail : aeval ζ (tailQ n k) = qPoch (ζ ^ (4 * (k + 1))) (ζ ^ 4) (n - 1 - k) := by
      unfold tailQ qPoch; simp
    have hqp : ∏ j ∈ (range k).erase c, (1 - ζ * (ζ ^ 4) ^ j) =
        ∏ j ∈ (range k).erase c, (1 - ζ ^ (1 + 4 * j)) := by
      refine Finset.prod_congr rfl fun j _ => by congr 1; ring
    rw [hqi, htail, hqp]
  rw [Finset.sum_congr rfl hderiv_term, ← Finset.mul_sum]
  suffices hsum : ∑ k ∈ Finset.Ico (c + 1) n, g k = 0 by rw [hsum, mul_zero]
  -- Pair `k ↔ n + c - k`!
  have hpair : ∀ k ∈ Finset.Ico (c + 1) n, g (n + c - k) = -g k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    set k' : ℕ := n + c - k
    have hk'_mem : c + 1 ≤ k' ∧ k' < n := by omega
    -- Factor out common `range (c + 1)` from `symPoch 1 4 k` and `range c` from `qPoch_omit_c`!
    have hg_split : ∀ m, c + 1 ≤ m → m < n →
        g m =
          C (qPoch ζ (ζ ^ 4) c) * evalAtQ ζ (symPoch 1 4 (c + 1)) *
          (C ((-1 : ℂ) ^ m * qInt ζ (8 * m + 1) *
            (∏ j ∈ Finset.Ico (c + 1) m, (1 - ζ ^ (1 + 4 * j))) *
            (∏ i ∈ Finset.Ico m (n - 1), (1 - ζ ^ (4 * (i + 1)))) * ζ ^ (2 * m * m + m)) *
          ((∏ j ∈ Finset.Ico (c + 1) m, (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X)) *
            ∏ i ∈ Finset.Ico m (n - 1), (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X))) := by
      intro m hm1 hm2
      dsimp only [g]
      have hqp_er : ∏ j ∈ (range m).erase c, (1 - ζ ^ (1 + 4 * j)) =
          qPoch ζ (ζ ^ 4) c * ∏ j ∈ Finset.Ico (c + 1) m, (1 - ζ ^ (1 + 4 * j)) := by
        have hdisj : Disjoint (range c) (Finset.Ico (c + 1) m) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
        have hunion : (range m).erase c = range c ∪ Finset.Ico (c + 1) m := by
          ext x; simp only [Finset.mem_erase, mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hunion, Finset.prod_union hdisj]
        congr 1; unfold qPoch; refine Finset.prod_congr rfl fun j _ => by congr 1; ring
      have htail_eq : qPoch (ζ ^ (4 * (m + 1))) (ζ ^ 4) (n - 1 - m) =
          ∏ i ∈ Finset.Ico m (n - 1), (1 - ζ ^ (4 * (i + 1))) := by
        unfold qPoch
        refine Finset.prod_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨i - m, mem_range.mpr (by omega), by omega⟩
        · intro j _; congr 1; ring
      have hsym_split : evalAtQ ζ (symPoch 1 4 m) =
          evalAtQ ζ (symPoch 1 4 (c + 1)) *
          ∏ j ∈ Finset.Ico (c + 1) m, (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) := by
        rw [evalAtQ_symPoch, evalAtQ_symPoch, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          ← Finset.prod_Ico_consecutive _ (Nat.zero_le (c + 1)) hm1]
      rw [hqp_er, htail_eq, hsym_split, evalAtQ_tailD]
      simp only [C_mul]; ring
    rw [hg_split k' hk'_mem.1 hk'_mem.2, hg_split k hk.1 hk.2, ← mul_neg]
    congr 1
    -- Pair `Ico (c + 1) k'` with `Ico k (n - 1)` via `j ↦ n + c - 1 - j`!
    have hX1 : ∏ j ∈ Finset.Ico (c + 1) k', (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) =
        C (∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (2 * (1 + 4 * j))) *
        ∏ i ∈ Finset.Ico k (n - 1), (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) := by
      have hbi : ∏ j ∈ Finset.Ico (c + 1) k', (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) =
          ∏ j ∈ Finset.Ico (c + 1) k', (C (ζ ^ (2 * (1 + 4 * j))) *
            (C (1 + ζ ^ (8 * (n + c - 1 - j + 1))) - C (ζ ^ (4 * (n + c - 1 - j + 1))) * X)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hmul : ζ ^ (4 * (n + c - 1 - j + 1)) * ζ ^ (1 + 4 * j) = 1 := by
          rw [← pow_add, show 4 * (n + c - 1 - j + 1) + (1 + 4 * j) = n * 5 by omega,
            pow_mul, hζn, one_pow]
        rw [show 8 * (n + c - 1 - j + 1) = 2 * (4 * (n + c - 1 - j + 1)) by ring]
        exact linFactor_neg_exp hmul
      rw [hbi, Finset.prod_mul_distrib, map_prod]
      refine congrArg (HMul.hMul _) ?_
      refine Finset.prod_bij (fun j _ => n + c - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨n + c - 1 - i, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hX2 : ∏ i ∈ Finset.Ico k' (n - 1), (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) =
        C (∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (8 * (i + 1))) *
        ∏ j ∈ Finset.Ico (c + 1) k, (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) := by
      have hbi : ∏ i ∈ Finset.Ico k' (n - 1), (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) =
          ∏ i ∈ Finset.Ico k' (n - 1), (C (ζ ^ (8 * (i + 1))) *
            (C (1 + ζ ^ (2 * (1 + 4 * (n + c - 1 - i)))) - C (ζ ^ (1 + 4 * (n + c - 1 - i))) * X)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hmul : ζ ^ (1 + 4 * (n + c - 1 - i)) * ζ ^ (4 * (i + 1)) = 1 := by
          rw [← pow_add, show (1 + 4 * (n + c - 1 - i)) + 4 * (i + 1) = n * 5 by omega,
            pow_mul, hζn, one_pow]
        rw [show 8 * (i + 1) = 2 * (4 * (i + 1)) by ring]
        exact linFactor_neg_exp hmul
      rw [hbi, Finset.prod_mul_distrib, map_prod]
      refine congrArg (HMul.hMul _) ?_
      refine Finset.prod_bij (fun i _ => n + c - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨n + c - 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i _; rfl
    have hP1 : ∏ j ∈ Finset.Ico (c + 1) k', (1 - ζ ^ (1 + 4 * j)) =
        (-1 : ℂ) ^ (k' - (c + 1)) * (∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (1 + 4 * j)) *
        ∏ i ∈ Finset.Ico k (n - 1), (1 - ζ ^ (4 * (i + 1))) := by
      have hbi : ∏ j ∈ Finset.Ico (c + 1) k', (1 - ζ ^ (1 + 4 * j)) =
          ∏ j ∈ Finset.Ico (c + 1) k', ((-1 : ℂ) * ζ ^ (1 + 4 * j) * (1 - ζ ^ (4 * (n + c - 1 - j + 1)))) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have h := one_sub_neg_exp (ζ := ζ) (e₁ := 4 * (n + c - 1 - j + 1)) (e₂ := 1 + 4 * j) (by
          rw [← pow_add, show 4 * (n + c - 1 - j + 1) + (1 + 4 * j) = n * 5 by omega,
            pow_mul, hζn, one_pow])
        rw [h]; ring
      rw [hbi, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
      congr 1
      refine Finset.prod_bij (fun j _ => n + c - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨n + c - 1 - i, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hP2 : ∏ i ∈ Finset.Ico k' (n - 1), (1 - ζ ^ (4 * (i + 1))) =
        (-1 : ℂ) ^ (n - 1 - k') * (∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (4 * (i + 1))) *
        ∏ j ∈ Finset.Ico (c + 1) k, (1 - ζ ^ (1 + 4 * j)) := by
      have hbi : ∏ i ∈ Finset.Ico k' (n - 1), (1 - ζ ^ (4 * (i + 1))) =
          ∏ i ∈ Finset.Ico k' (n - 1), ((-1 : ℂ) * ζ ^ (4 * (i + 1)) * (1 - ζ ^ (1 + 4 * (n + c - 1 - i)))) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have h := one_sub_neg_exp (ζ := ζ) (e₁ := 1 + 4 * (n + c - 1 - i)) (e₂ := 4 * (i + 1)) (by
          rw [← pow_add, show (1 + 4 * (n + c - 1 - i)) + 4 * (i + 1) = n * 5 by omega,
            pow_mul, hζn, one_pow])
        rw [h]; ring
      rw [hbi, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
      congr 1
      refine Finset.prod_bij (fun i _ => n + c - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨n + c - 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i _; rfl
    have hqi : qInt ζ (8 * k' + 1) = -(ζ ^ (8 * k + 1))⁻¹ * qInt ζ (8 * k + 1) := by
      refine qInt_pair_neg hn0 hζn hζ1 ⟨10, by omega⟩
    have hsign : (-1 : ℂ) ^ k' * (-1 : ℂ) ^ (k' - (c + 1)) * (-1 : ℂ) ^ (n - 1 - k') = (-1 : ℂ) ^ k := by
      rw [← pow_add, ← pow_add]
      have h1 : k' + (k' - (c + 1)) + (n - 1 - k') = k + 2 * (4 * c - k) := by omega
      rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hζ_comb :
        (∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (1 + 4 * j)) *
        (∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (2 * (1 + 4 * j))) *
        ((∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (4 * (i + 1))) *
          (∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (8 * (i + 1)))) *
        (ζ ^ (8 * k + 1))⁻¹ * ζ ^ (2 * k' * k' + k') = ζ ^ (2 * k * k + k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have h1 : ∏ j ∈ Finset.Ico (c + 1) k', (ζ ^ (1 + 4 * j) * ζ ^ (2 * (1 + 4 * j))) =
          ζ ^ (∑ j ∈ Finset.Ico (c + 1) k', (3 + 12 * j)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add]; congr 1; ring
      have h2 : ∏ i ∈ Finset.Ico k' (n - 1), (ζ ^ (4 * (i + 1)) * ζ ^ (8 * (i + 1))) =
          ζ ^ (∑ i ∈ Finset.Ico k' (n - 1), (12 * (i + 1))) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]; congr 1; ring
      have hsum_3_12 : ∀ m, ∑ j ∈ range m, (3 + 12 * j) = 6 * m * m - 3 * m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hle : 3 * m ≤ 6 * m * m := by
            cases m with
            | zero => simp
            | succ t => nlinarith
          have hle2 : 3 * (m + 1) ≤ 6 * (m + 1) * (m + 1) := by nlinarith
          zify [hle, hle2]; ring
      have hsum_12 : ∀ m, ∑ i ∈ range m, (12 * (i + 1)) = 6 * m * (m + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      have hs1 : ∑ j ∈ Finset.Ico (c + 1) k', (3 + 12 * j) =
          (6 * k' * k' - 3 * k') - (6 * (c + 1) * (c + 1) - 3 * (c + 1)) := by
        have hadd := Finset.sum_Ico_consecutive (f := fun j => 3 + 12 * j)
          (Nat.zero_le (c + 1)) hk'_mem.1
        simp only [Nat.Ico_zero_eq_range, hsum_3_12] at hadd
        omega
      have hs2 : ∑ i ∈ Finset.Ico k' (n - 1), (12 * (i + 1)) =
          6 * (n - 1) * n - 6 * k' * (k' + 1) := by
        have hadd := Finset.sum_Ico_consecutive (f := fun i => 12 * (i + 1))
          (Nat.zero_le k') (by omega : k' ≤ n - 1)
        simp only [Nat.Ico_zero_eq_range, hsum_12, Nat.sub_add_cancel hn0] at hadd
        omega
      rw [h1, h2, hs1, hs2]
      apply mul_right_cancel₀ (pow_ne_zero (8 * k + 1) hζ_ne)
      have hcancel : ∀ (A B : ℂ), B ≠ 0 → A * B⁻¹ * B = A := by
        intro A B hB; rw [mul_assoc, inv_mul_cancel₀ hB, mul_one]
      rw [show ζ ^ ((6 * k' * k' - 3 * k') - (6 * (c + 1) * (c + 1) - 3 * (c + 1))) *
          ζ ^ (6 * (n - 1) * n - 6 * k' * (k' + 1)) * (ζ ^ (8 * k + 1))⁻¹ *
          ζ ^ (2 * k' * k' + k') * ζ ^ (8 * k + 1) =
          (ζ ^ ((6 * k' * k' - 3 * k') - (6 * (c + 1) * (c + 1) - 3 * (c + 1))) *
          ζ ^ (6 * (n - 1) * n - 6 * k' * (k' + 1)) * ζ ^ (2 * k' * k' + k')) *
          (ζ ^ (8 * k + 1))⁻¹ * ζ ^ (8 * k + 1) by ring]
      rw [hcancel _ _ (pow_ne_zero _ hζ_ne), ← pow_add, ← pow_add, ← pow_add]
      have hle_a : 3 * k' ≤ 6 * k' * k' := by
        have : 1 ≤ k' := by omega
        nlinarith
      have hle_b : 3 * (c + 1) ≤ 6 * (c + 1) * (c + 1) := by nlinarith
      have hle_c : 6 * (c + 1) * (c + 1) - 3 * (c + 1) ≤ 6 * k' * k' - 3 * k' := by
        have h1' : (c + 1) ≤ k' := hk'_mem.1
        zify [hle_a, hle_b]
        nlinarith
      have hle_d : 6 * k' * (k' + 1) ≤ 6 * (n - 1) * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) (by omega)
      have hexp : ((6 * k' * k' - 3 * k') - (6 * (c + 1) * (c + 1) - 3 * (c + 1))) +
          (6 * (n - 1) * n - 6 * k' * (k' + 1)) + (2 * k' * k' + k') =
          (2 * k * k + k + (8 * k + 1)) + n * (35 * c - 10 - 5 * k) := by
        have hle_q : 10 + 5 * k ≤ 35 * c := by omega
        have hk'_z : (k' : ℤ) = 5 * (c : ℤ) + 1 - k := by omega
        have hn_z : (n : ℤ) = 4 * (c : ℤ) + 1 := by omega
        have hq_z : ((35 * c - 10 - 5 * k : ℕ) : ℤ) = 35 * (c : ℤ) - 10 - 5 * k := by omega
        zify [hle_a, hle_b, hle_c, hle_d, hn0]
        rw [hk'_z, hn_z, hq_z]; ring
      rw [hexp, pow_add, pow_mul, hζn, one_pow, mul_one]
    rw [hX1, hX2, hP1, hP2, hqi]
    generalize ∏ j ∈ Finset.Ico (c + 1) k, (C (1 + ζ ^ (2 * (1 + 4 * j))) - C (ζ ^ (1 + 4 * j)) * X) = PX1
    generalize ∏ i ∈ Finset.Ico k (n - 1), (C (1 + ζ ^ (8 * (i + 1))) - C (ζ ^ (4 * (i + 1))) * X) = PX2
    rw [show C ((-1 : ℂ) ^ k' * (-(ζ ^ (8 * k + 1))⁻¹ * qInt ζ (8 * k + 1)) *
        ((-1) ^ (k' - (c + 1)) * (∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (1 + 4 * j)) *
          ∏ i ∈ Finset.Ico k (n - 1), (1 - ζ ^ (4 * (i + 1)))) *
        ((-1) ^ (n - 1 - k') * (∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (4 * (i + 1))) *
          ∏ j ∈ Finset.Ico (c + 1) k, (1 - ζ ^ (1 + 4 * j))) *
        ζ ^ (2 * k' * k' + k')) *
        (C (∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (2 * (1 + 4 * j))) * PX2 *
          (C (∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (8 * (i + 1))) * PX1)) =
        -C (((-1 : ℂ) ^ k' * (-1) ^ (k' - (c + 1)) * (-1) ^ (n - 1 - k')) * qInt ζ (8 * k + 1) *
          (∏ j ∈ Finset.Ico (c + 1) k, (1 - ζ ^ (1 + 4 * j))) *
          (∏ i ∈ Finset.Ico k (n - 1), (1 - ζ ^ (4 * (i + 1)))) *
          ((∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (1 + 4 * j)) *
            (∏ j ∈ Finset.Ico (c + 1) k', ζ ^ (2 * (1 + 4 * j))) *
            ((∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (4 * (i + 1))) *
              (∏ i ∈ Finset.Ico k' (n - 1), ζ ^ (8 * (i + 1)))) *
            (ζ ^ (8 * k + 1))⁻¹ * ζ ^ (2 * k' * k' + k'))) * (PX1 * PX2) by
      simp only [C_mul, C_neg]; ring]
    rw [hsign, hζ_comb]
    ring
  have hrev : ∑ k ∈ Finset.Ico (c + 1) n, g k = ∑ k ∈ Finset.Ico (c + 1) n, g (n + c - k) := by
    refine Finset.sum_bij (fun k _ => n + c - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨n + c - k, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk; congr 1; omega
  have hsum_neg : ∑ k ∈ Finset.Ico (c + 1) n, g k = -(∑ k ∈ Finset.Ico (c + 1) n, g k) := by
    calc ∑ k ∈ Finset.Ico (c + 1) n, g k = ∑ k ∈ Finset.Ico (c + 1) n, g (n + c - k) := hrev
      _ = ∑ k ∈ Finset.Ico (c + 1) n, (-g k) := Finset.sum_congr rfl hpair
      _ = -(∑ k ∈ Finset.Ico (c + 1) n, g k) := Finset.sum_neg_distrib (f := g)
  have h2 : (2 : Polynomial ℂ) * ∑ k ∈ Finset.Ico (c + 1) n, g k = 0 := by
    have := add_eq_zero_iff_eq_neg.mpr hsum_neg
    rw [← two_mul] at this
    exact this
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **R-part of Lemma 3.2:**
For every `(n + 3) / 4 ≤ j ≤ (n - 1) / 2`, `(X - C (ζ^(4*j) + (ζ^(4*j))⁻¹))^2` divides
`derivQAt ζ (N_R n)`. -/
theorem X_sub_C_sq_dvd_derivQAt_N_R {n j : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1)
    (hj1 : (n + 3) / 4 ≤ j) (hj2 : j ≤ (n - 1) / 2) :
    (X - C ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j) +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j))⁻¹)) ^ 2 ∣
      derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) (N_R n) := by
  have hn0 : 0 < n := by omega
  have htail0 := derivQAt_N_R_tail_eq_zero hn1 hn4
  have hhead0 := evalAtQ_N_R_head_small_eq_zero hn1 hn4
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0.ne'
  generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hprim htail0 hhead0 ⊢
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  set c : ℕ := (n - 1) / 4
  have hsplit : N_R n = N_R_head_small n * tailD n c + N_R_tail n := by
    unfold N_R N_R_head_small N_R_tail
    dsimp only
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (c + 1)) (by omega : c + 1 ≤ n)]
    congr 1
    rw [Nat.Ico_zero_eq_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hk)
    unfold termNR
    rw [← tailD_split hk_le (by omega : c ≤ n - 1), ← mul_assoc]
  rw [hsplit, derivQAt_add, htail0, add_zero, derivQAt_mul, hhead0, zero_mul, add_zero]
  refine dvd_mul_of_dvd_right ?_ _
  -- `evalAtQ ζ (tailD n c)` contains both `j - 1` and `n - j - 1`!
  rw [evalAtQ_tailD]
  have h_nj : n - j - 1 ∈ Finset.Ico c (n - 1) := Finset.mem_Ico.mpr (by omega)
  have h_j : j - 1 ∈ (Finset.Ico c (n - 1)).erase (n - j - 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr (by omega)⟩
  rw [← Finset.mul_prod_erase _ _ h_nj, ← Finset.mul_prod_erase _ _ h_j, sq]
  refine mul_dvd_mul ?_ (dvd_mul_of_dvd_left ?_ _)
  · have hpow : ζ ^ (4 * (n - j - 1 + 1)) = (ζ ^ (4 * j))⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero (4 * j) hζ_ne)
      rw [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), ← pow_add,
        show 4 * (n - j - 1 + 1) + 4 * j = 4 * n by omega,
        mul_comm 4 n, pow_mul, hζn, one_pow]
    have h8 : ζ ^ (8 * (n - j - 1 + 1)) = ζ ^ (2 * (4 * (n - j - 1 + 1))) := by ring
    rw [h8, show ζ ^ (4 * j) + (ζ ^ (4 * j))⁻¹ =
        ζ ^ (4 * (n - j - 1 + 1)) + (ζ ^ (4 * (n - j - 1 + 1)))⁻¹ by
      rw [hpow, inv_inv, add_comm]]
    exact X_sub_C_dvd_linFactor hζ_ne _
  · have h8 : 8 * (j - 1 + 1) = 2 * (4 * j) := by omega
    have h4 : 4 * (j - 1 + 1) = 4 * j := by omega
    rw [h8, h4]
    exact X_sub_C_dvd_linFactor hζ_ne (4 * j)

end RPartResidue

section LPartResidue

/-- Specialization of `quad_sum_eval` to `ℂ`: holds for any `A₀, q : ℂ` as long as the
actual denominators appearing in `quadSum A₀ q M` and `rhsS A₀ q M` are nonzero.
Proved by applying `quad_sum_eval` in `RatFunc ℂ` (with indeterminate `A = RatFunc.X`)
and evaluating the cleared-denominator polynomial identity at `A₀`. -/
lemma quad_sum_eval_complex {q A₀ : ℂ} (hq : q ≠ 0) (M : ℕ)
    (hq_ne : ∀ j, 1 ≤ j → j ≤ 2 * M + 2 → 1 - q ^ (2 * j) ≠ 0)
    (hA0 : 1 - A₀ ≠ 0)
    (hD1 : qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) M ≠ 0)
    (hD2 : qPoch (A₀ * q ^ (4 + 2 * M)) (q ^ 4) M ≠ 0) :
    quadSum A₀ q M = rhsS A₀ q M := by
  set qC : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) (C q)
  set A : RatFunc ℂ := RatFunc.X
  have hqC_ne : qC ≠ 0 := by
    intro h0
    have h1 : (C q : Polynomial ℂ) = 0 := (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0
    exact hq (C_eq_zero.mp h1)
  have hqC_nat : ∀ k : ℕ, algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (q ^ k)) = qC ^ k := by
    intro k; simp [qC, ← map_pow]
  have hA_map : algebraMap (Polynomial ℂ) (RatFunc ℂ) X = A := RatFunc.algebraMap_X
  have h1Xc_ne : ∀ c : ℂ, 1 - A * algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c) ≠ 0 := by
    intro c hz
    have h1 : (1 - X * C c : Polynomial ℂ) = 0 := by
      apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      rw [map_zero, map_sub, map_one, map_mul, hA_map]; exact hz
    have h2 := congr_arg (Polynomial.eval 0) h1
    simp at h2
  have hqC_pow : ∀ k : ℤ, qC ^ k = algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (q ^ k)) := by
    intro k
    cases k with
    | ofNat m => exact (hqC_nat m).symm
    | negSucc m =>
      rw [zpow_negSucc, zpow_negSucc]
      have hne : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq
      have hne_rf : qC ^ (m + 1) ≠ 0 := pow_ne_zero _ hqC_ne
      apply mul_right_cancel₀ hne_rf
      rw [inv_mul_cancel₀ hne_rf, ← hqC_nat (m + 1), ← map_mul, ← C_mul,
        inv_mul_cancel₀ hne, map_one, map_one]
  have hquad_rf : quadSum A qC M = rhsS A qC M := by
    refine quad_sum_eval hqC_ne M A ?_ ?_
    · intro j hj1 hj2 h0
      have h1 : (1 - C (q ^ (2 * j)) : Polynomial ℂ) = 0 := by
        apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
        rw [map_zero, map_sub, map_one, hqC_nat]; exact h0
      have h2 := congr_arg (Polynomial.eval 0) h1
      simp only [eval_sub, eval_one, eval_C, eval_zero] at h2
      exact hq_ne j hj1 hj2 h2
    · intro j _ _ _
      rw [hqC_pow j]
      exact h1Xc_ne (q ^ j)
  -- Clear denominators in `Polynomial ℂ`:
  set D_poly : Polynomial ℂ :=
    (1 - X) * qPoch (X * C (q ^ (2 - ((2 * M : ℕ) : ℤ)))) (C (q ^ 4)) M *
      qPoch (X * C (q ^ (4 + 2 * M))) (C (q ^ 4)) M
  set P_term : ℕ → Polynomial ℂ := fun s =>
    C ((-1 : ℂ) ^ s * q ^ (3 * s * s) * (q ^ (-1 : ℤ)) ^ s *
      qPoch (q ^ (2 + 2 * M)) (q ^ 2) s * qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) s *
      (qPoch (q ^ 4) (q ^ 4) s)⁻¹) *
    X ^ s * (1 - X * C (q ^ (6 * s))) * qPoch X (C (q ^ 2)) s *
    qPoch (X * C (q ^ (2 - ((2 * M : ℕ) : ℤ))) * (C (q ^ 4)) ^ s) (C (q ^ 4)) (M - s) *
    qPoch (X * C (q ^ (4 + 2 * M)) * (C (q ^ 4)) ^ s) (C (q ^ 4)) (M - s)
  set r : ℕ := (M + 1) / 2
  set R_poly : Polynomial ℂ :=
    (1 - X) * qPoch (X * C (q ^ (2 * M))) (C ((q ^ 4)⁻¹)) r *
    qPoch (X * C (q ^ (2 - ((2 * M : ℕ) : ℤ))) * (C (q ^ 4)) ^ r) (C (q ^ 4)) (M - r) *
    qPoch (X * C (q ^ (4 + 2 * M))) (C (q ^ 4)) M
  have hq4_ne : ∀ s ≤ M, qPoch (q ^ 4) (q ^ 4) s ≠ 0 := by
    intro s hs
    unfold qPoch
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [mem_range] at hj
    have hpow : q ^ 4 * (q ^ 4) ^ j = q ^ (2 * (2 * j + 2)) := by ring
    rw [hpow]
    exact hq_ne (2 * j + 2) (by omega) (by omega)
  have hpoly_eq : ∑ s ∈ range (M + 1), P_term s = R_poly := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    rw [map_sum]
    have hmul := congr_arg (fun z => algebraMap (Polynomial ℂ) (RatFunc ℂ) D_poly * z) hquad_rf
    have hD_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) D_poly =
        (1 - A) * qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ))) (qC ^ 4) M *
          qPoch (A * qC ^ (4 + 2 * M)) (qC ^ 4) M := by
      have hqC_def : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C q) = qC := rfl
      simp only [D_poly, map_mul, map_sub, map_one, map_pow, qPoch_map, hA_map, hqC_def, ← hqC_pow]
    have hR_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) R_poly =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) D_poly * rhsS A qC M := by
      rw [hD_rf]
      unfold rhsS
      have hsplit : qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ))) (qC ^ 4) M =
          qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ))) (qC ^ 4) r *
          qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ)) * (qC ^ 4) ^ r) (qC ^ 4) (M - r) := by
        rw [← qPoch_add, Nat.add_sub_cancel' (by omega)]
      have hne_r : qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ))) (qC ^ 4) r ≠ 0 := by
        unfold qPoch
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        have h1 : A * qC ^ (2 - ((2 * M : ℕ) : ℤ)) * (qC ^ 4) ^ j =
            A * algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ j)) := by
          rw [hqC_pow, C_mul, map_mul, ← mul_assoc]; congr 1
          rw [← pow_mul, ← pow_mul, hqC_nat]
        rw [h1]
        exact h1Xc_ne _
      have hq4inv : (qC ^ 4)⁻¹ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (C ((q ^ 4)⁻¹)) := by
        have h1 : (qC ^ 4)⁻¹ = qC ^ (-4 : ℤ) := by rw [zpow_neg, zpow_ofNat]
        rw [h1, hqC_pow, zpow_neg, zpow_ofNat]
      have hqC_def : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C q) = qC := rfl
      simp only [R_poly, map_mul, map_sub, map_one, map_pow, qPoch_map, hA_map, hqC_def, ← hqC_pow]
      rw [← hq4inv, hsplit]
      dsimp only [r] at hne_r ⊢
      field_simp [hne_r]
    rw [hR_rf, ← hmul]
    unfold quadSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_le : s ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [hD_rf]
    have hsplit1 : qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ))) (qC ^ 4) M =
        qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ))) (qC ^ 4) s *
        qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ)) * (qC ^ 4) ^ s) (qC ^ 4) (M - s) := by
      rw [← qPoch_add, Nat.add_sub_cancel' hs_le]
    have hsplit2 : qPoch (A * qC ^ (4 + 2 * M)) (qC ^ 4) M =
        qPoch (A * qC ^ (4 + 2 * M)) (qC ^ 4) s *
        qPoch (A * qC ^ (4 + 2 * M) * (qC ^ 4) ^ s) (qC ^ 4) (M - s) := by
      rw [← qPoch_add, Nat.add_sub_cancel' hs_le]
    have h1A_ne : 1 - A ≠ 0 := by
      have := h1Xc_ne 1; simpa only [map_one, mul_one] using this
    have hne_s1 : qPoch (A * qC ^ (2 - ((2 * M : ℕ) : ℤ))) (qC ^ 4) s ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have h1 : A * qC ^ (2 - ((2 * M : ℕ) : ℤ)) * (qC ^ 4) ^ j =
          A * algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ j)) := by
        rw [hqC_pow, C_mul, map_mul, ← mul_assoc]; congr 1
        rw [← pow_mul, ← pow_mul, hqC_nat]
      rw [h1]; exact h1Xc_ne _
    have hne_s2 : qPoch (A * qC ^ (4 + 2 * M)) (qC ^ 4) s ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have h1 : A * qC ^ (4 + 2 * M) * (qC ^ 4) ^ j =
          A * algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (q ^ (4 + 2 * M) * (q ^ 4) ^ j)) := by
        rw [C_mul, map_mul, hqC_nat, ← pow_mul, ← pow_mul, hqC_nat, mul_assoc]
      rw [h1]; exact h1Xc_ne _
    have hne_q4 : qPoch (qC ^ 4) (qC ^ 4) s ≠ 0 := by
      have hqC_def : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C q) = qC := rfl
      have h1 : qPoch (qC ^ 4) (qC ^ 4) s =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (qPoch (q ^ 4) (q ^ 4) s)) := by
        unfold qPoch
        simp only [map_prod, map_sub, map_one, map_mul, map_pow, hqC_def]
      rw [h1]; intro hz
      exact hq4_ne s hs_le (C_eq_zero.mp ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hz))
    unfold termS
    have hqC_def : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C q) = qC := rfl
    have hC_expand : algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (C ((-1 : ℂ) ^ s * q ^ (3 * s * s) * (q ^ (-1 : ℤ)) ^ s *
          qPoch (q ^ (2 + 2 * M)) (q ^ 2) s * qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) s *
          (qPoch (q ^ 4) (q ^ 4) s)⁻¹)) =
        (-1 : RatFunc ℂ) ^ s * qC ^ (3 * s * s) * (qC⁻¹) ^ s *
          qPoch (qC ^ (2 + 2 * M)) (qC ^ 2) s * qPoch (qC ^ (-((2 * M : ℕ) : ℤ))) (qC ^ 2) s *
          (qPoch (qC ^ 4) (qC ^ 4) s)⁻¹ := by
      have hqp_C : ∀ (a b : ℂ) (k : ℕ), algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (qPoch a b k)) =
          qPoch (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C a))
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C b)) k := by
        intro a b k; unfold qPoch; simp only [map_prod, map_sub, map_one, map_mul, map_pow]
      have hqinv : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (q ^ (-1 : ℤ))) = qC⁻¹ := by
        rw [← hqC_pow (-1), zpow_neg_one]
      have hq4inv_p : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (qPoch (q ^ 4) (q ^ 4) s)⁻¹) =
          (qPoch (qC ^ 4) (qC ^ 4) s)⁻¹ := by
        apply mul_right_cancel₀ hne_q4
        rw [inv_mul_cancel₀ hne_q4]
        have h1 : qPoch (qC ^ 4) (qC ^ 4) s =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (qPoch (q ^ 4) (q ^ 4) s)) := by
          rw [hqp_C, hqC_nat]
        rw [h1, ← map_mul, ← C_mul, inv_mul_cancel₀ (hq4_ne s hs_le), map_one, map_one]
      simp only [C_mul, map_mul, C_pow, map_pow, C_neg, map_neg, map_one, hqp_C, hqinv, hq4inv_p,
        hqC_def, ← hqC_pow]
    dsimp only [P_term]
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, hC_expand]
    simp only [map_mul, map_pow, map_sub, map_one, qPoch_map, hA_map, hqC_def, ← hqC_pow]
    rw [hsplit1, hsplit2, div_eq_mul_inv A qC, mul_pow]
    field_simp [h1A_ne, hne_s1, hne_s2, hne_q4]
  -- Now evaluate `hpoly_eq` at `A₀` and divide by `D_poly.eval A₀ ≠ 0`!
  have hev := congr_arg (Polynomial.eval A₀) hpoly_eq
  have hqp_ev : ∀ (a b : Polynomial ℂ) (k : ℕ),
      (qPoch a b k).eval A₀ = qPoch (a.eval A₀) (b.eval A₀) k := by
    intro a b k; unfold qPoch; simp [eval_prod]
  have hD_eval : D_poly.eval A₀ =
      (1 - A₀) * qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) M *
        qPoch (A₀ * q ^ (4 + 2 * M)) (q ^ 4) M := by
    simp only [D_poly, eval_mul, eval_sub, eval_one, eval_X, eval_C, hqp_ev]
  have hD_ne : D_poly.eval A₀ ≠ 0 := by
    rw [hD_eval]; exact mul_ne_zero (mul_ne_zero hA0 hD1) hD2
  apply mul_left_cancel₀ hD_ne
  have hL : D_poly.eval A₀ * quadSum A₀ q M = (∑ s ∈ range (M + 1), P_term s).eval A₀ := by
    unfold quadSum
    rw [Finset.mul_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_le : s ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hsplit1 : qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) M =
        qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) s *
        qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ s) (q ^ 4) (M - s) := by
      rw [← qPoch_add, Nat.add_sub_cancel' hs_le]
    have hsplit2 : qPoch (A₀ * q ^ (4 + 2 * M)) (q ^ 4) M =
        qPoch (A₀ * q ^ (4 + 2 * M)) (q ^ 4) s *
        qPoch (A₀ * q ^ (4 + 2 * M) * (q ^ 4) ^ s) (q ^ 4) (M - s) := by
      rw [← qPoch_add, Nat.add_sub_cancel' hs_le]
    have hne1 : qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) s ≠ 0 :=
      left_ne_zero_of_mul (hsplit1 ▸ hD1)
    have hne2 : qPoch (A₀ * q ^ (4 + 2 * M)) (q ^ 4) s ≠ 0 :=
      left_ne_zero_of_mul (hsplit2 ▸ hD2)
    unfold termS
    rw [hD_eval]
    dsimp only [P_term]
    rw [eval_mul, eval_mul, eval_mul, eval_mul, eval_mul, eval_C, eval_pow, eval_X,
      eval_sub, eval_one, eval_mul, eval_X, eval_C, hqp_ev, hqp_ev, hqp_ev]
    simp only [eval_mul, eval_pow, eval_X, eval_C]
    rw [hsplit1, hsplit2, zpow_neg_one, div_eq_mul_inv A₀ q, mul_pow]
    have hne3 : qPoch (q ^ 4) (q ^ 4) s ≠ 0 := hq4_ne s hs_le
    generalize qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) s = g1 at hne1 ⊢
    generalize qPoch (A₀ * q ^ (4 + 2 * M)) (q ^ 4) s = g2 at hne2 ⊢
    generalize qPoch (q ^ 4) (q ^ 4) s = g3 at hne3 ⊢
    generalize qPoch A₀ (q ^ 2) s = g4
    generalize qPoch (q ^ (2 + 2 * M)) (q ^ 2) s = g5
    generalize qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) s = g6
    generalize qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ s) (q ^ 4) (M - s) = g7
    generalize qPoch (A₀ * q ^ (4 + 2 * M) * (q ^ 4) ^ s) (q ^ 4) (M - s) = g8
    field_simp [hA0, hne1, hne2, hne3]
  have hR : D_poly.eval A₀ * rhsS A₀ q M = R_poly.eval A₀ := by
    unfold rhsS
    have hsplit1 : qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) M =
        qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) r *
        qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ r) (q ^ 4) (M - r) := by
      rw [← qPoch_add, Nat.add_sub_cancel' (by omega)]
    have hne_r : qPoch (A₀ * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) r ≠ 0 :=
      left_ne_zero_of_mul (hsplit1 ▸ hD1)
    simp only [R_poly, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow, hqp_ev]
    rw [hD_eval, hsplit1]
    dsimp only [r] at hne_r ⊢
    field_simp [hne_r]
  rw [hL, hR, hev]

/-- Pure `q`-Pochhammer ratio identity for `U2(0) / U1(0)` in Block 1 vs Block 2,
proved over `ℂ` by induction on `M` (factor-by-factor matching on `M` even vs odd). -/
lemma U20_ratio_pure {q : ℂ} (hq : q ≠ 0) (M : ℕ)
    (heven : ∀ k : ℤ, k ≠ 0 → Even k → |k| ≤ 8 * (M : ℤ) + 4 → 1 - q ^ k ≠ 0) :
    -(1 - q ^ ((4 + 6 * M : ℕ) : ℤ)) / (1 - q ^ (-(2 + 6 * (M : ℤ)))) *
      (qPoch (q ^ 2) (q ^ 2) M * qPoch (q ^ (-2 : ℤ)) (q ^ (-2 : ℤ)) M *
        qPoch (q ^ ((2 * M + 2 : ℕ) : ℤ)) (q ^ 2) (2 * M + 1) *
        qPoch (q ^ (-(6 * (M : ℤ) + 2))) (q ^ 2) (2 * M + 1)) /
      (qPoch (q ^ (2 - 4 * (M : ℤ))) (q ^ 4) (2 * M + 1) *
        qPoch (q ^ 4) (q ^ 4) (2 * M) *
        qPoch (q ^ (-(8 * (M : ℤ)))) (q ^ 4) (2 * M)) =
    -(1 - q ^ ((4 + 8 * M : ℕ) : ℤ)) *
      (qPoch (q ^ (-(2 + 4 * (M : ℤ)))) (q ^ (-4 : ℤ)) ((M + 1) / 2) /
        qPoch (q ^ (-(8 * (M : ℤ)))) (q ^ 4) ((M + 1) / 2)) /
      (qPoch (q ^ ((4 + 8 * M : ℕ) : ℤ)) (q ^ (-4 : ℤ)) ((M + 1) / 2) /
        qPoch (q ^ ((6 + 4 * M : ℕ) : ℤ)) (q ^ 4) ((M + 1) / 2)) := by
  -- Helper: `qPoch (q^a) (q^s) k` shift lemma:
  -- `qPoch (q^a) (q^s) (k + 1) = (1 - q^a) * qPoch (q^(a + s)) (q^s) k`
  -- `qPoch (q^a) (q^s) (k + 1) = qPoch (q^a) (q^s) k * (1 - q^(a + k * s))`
  have hqp_succ' : ∀ (a s : ℤ) (k : ℕ),
      qPoch (q ^ a) (q ^ s) (k + 1) = (1 - q ^ a) * qPoch (q ^ (a + s)) (q ^ s) k := by
    intro a s k; rw [qPoch_succ', ← zpow_add₀ hq]
  have hqp_succ : ∀ (a s : ℤ) (k : ℕ),
      qPoch (q ^ a) (q ^ s) (k + 1) = qPoch (q ^ a) (q ^ s) k * (1 - q ^ (a + k * s)) := by
    intro a s k
    rw [qPoch_succ, ← zpow_natCast (q ^ s) k, ← zpow_mul, ← zpow_add₀ hq]
    congr 3; ring
  have hdiv_left : ∀ {a b c : ℂ}, c ≠ 0 → c * a = b → a = b / c := by
    intro a b c hc h; exact (eq_div_iff hc).mpr (by rw [mul_comm]; exact h)
  induction M with
  | zero =>
    rw [show (0 + 1) / 2 = 0 by norm_num]
    simp only [mul_zero, add_zero, zero_add, sub_zero, neg_zero,
      qPoch_zero, qPoch_one, mul_one, one_mul, div_one, Nat.cast_zero]
    have h2 : 1 - q ^ (2 : ℤ) ≠ 0 := heven 2 (by omega) ⟨1, by ring⟩ (by norm_num)
    have hm2 : 1 - q ^ (-2 : ℤ) ≠ 0 := heven (-2) (by omega) ⟨-1, by ring⟩ (by norm_num)
    rw [zpow_ofNat] at h2
    have h2' : q ^ 2 - 1 ≠ 0 := fun h => h2 (by rw [← neg_sub, h, neg_zero])
    simp only [zpow_natCast]
    field_simp [h2, h2', hm2]
  | succ M ih =>
    have ih' := ih (fun k hk1 hk2 hk3 => heven k hk1 hk2 (by push_cast; omega))
    -- Express both sides at `M + 1` in terms of `M`!
    have hq2 : (q ^ 2 : ℂ) = q ^ (2 : ℤ) := rfl
    have hq4 : (q ^ 4 : ℂ) = q ^ (4 : ℤ) := rfl
    have hne_step : ∀ k : ℤ, k ≠ 0 → Even k → -(8 * (M : ℤ) + 12) ≤ k → k ≤ 8 * (M : ℤ) + 12 → 1 - q ^ k ≠ 0 := by
      intro k hk1 hk2 hk3 hk4
      exact heven k hk1 hk2 (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    -- Step relations for LHS factors:
    have hP1a : qPoch (q ^ (2 : ℤ)) (q ^ (2 : ℤ)) (M + 1) =
        qPoch (q ^ (2 : ℤ)) (q ^ (2 : ℤ)) M * (1 - q ^ (2 * (M : ℤ) + 2)) := by
      rw [hqp_succ]; congr 3; ring
    have hP1b : qPoch (q ^ (-2 : ℤ)) (q ^ (-2 : ℤ)) (M + 1) =
        qPoch (q ^ (-2 : ℤ)) (q ^ (-2 : ℤ)) M * (1 - q ^ (-(2 * (M : ℤ) + 2))) := by
      rw [hqp_succ]; congr 3; ring
    have hP2 : (1 - q ^ (2 * (M : ℤ) + 2)) *
        qPoch (q ^ (2 * (M : ℤ) + 4)) (q ^ (2 : ℤ)) (2 * M + 3) =
        qPoch (q ^ (2 * (M : ℤ) + 2)) (q ^ (2 : ℤ)) (2 * M + 1) *
          ((1 - q ^ (6 * (M : ℤ) + 4)) * (1 - q ^ (6 * (M : ℤ) + 6)) * (1 - q ^ (6 * (M : ℤ) + 8))) := by
      rw [show (2 * (M : ℤ) + 4) = (2 * (M : ℤ) + 2) + 2 by ring, ← hqp_succ',
        show 2 * M + 3 + 1 = ((2 * M + 1) + 1) + 1 + 1 by omega,
        hqp_succ, hqp_succ, hqp_succ]
      have e1 : 2 * (M : ℤ) + 2 + ((2 * M + 1 : ℕ) : ℤ) * 2 = 6 * M + 4 := by push_cast; ring
      have e2 : 2 * (M : ℤ) + 2 + ((2 * M + 1 + 1 : ℕ) : ℤ) * 2 = 6 * M + 6 := by push_cast; ring
      have e3 : 2 * (M : ℤ) + 2 + ((2 * M + 1 + 1 + 1 : ℕ) : ℤ) * 2 = 6 * M + 8 := by push_cast; ring
      rw [e1, e2, e3]; ring
    have hP3 : (1 - q ^ (-(2 * (M : ℤ) + 2))) *
        qPoch (q ^ (-(6 * (M : ℤ) + 8))) (q ^ (2 : ℤ)) (2 * M + 3) =
        qPoch (q ^ (-(6 * (M : ℤ) + 2))) (q ^ (2 : ℤ)) (2 * M + 1) *
          ((1 - q ^ (-(6 * (M : ℤ) + 8))) * (1 - q ^ (-(6 * (M : ℤ) + 6))) * (1 - q ^ (-(6 * (M : ℤ) + 4)))) := by
      have hL : qPoch (q ^ (-(6 * (M : ℤ) + 8))) (q ^ (2 : ℤ)) (2 * M + 3) =
          (1 - q ^ (-(6 * (M : ℤ) + 8))) * (1 - q ^ (-(6 * (M : ℤ) + 6))) *
          (1 - q ^ (-(6 * (M : ℤ) + 4))) *
          qPoch (q ^ (-(6 * (M : ℤ) + 2))) (q ^ (2 : ℤ)) (2 * M) := by
        rw [show 2 * M + 3 = ((2 * M) + 1) + 1 + 1 by omega, hqp_succ', hqp_succ', hqp_succ']
        have e1 : -(6 * (M : ℤ) + 8) + 2 = -(6 * M + 6) := by ring
        have e2 : -(6 * (M : ℤ) + 6) + 2 = -(6 * M + 4) := by ring
        have e3 : -(6 * (M : ℤ) + 4) + 2 = -(6 * M + 2) := by ring
        rw [e1, e2, e3]; ring
      have hR : qPoch (q ^ (-(6 * (M : ℤ) + 2))) (q ^ (2 : ℤ)) (2 * M + 1) =
          qPoch (q ^ (-(6 * (M : ℤ) + 2))) (q ^ (2 : ℤ)) (2 * M) *
          (1 - q ^ (-(2 * (M : ℤ) + 2))) := by
        rw [hqp_succ]; congr 3; push_cast; ring
      rw [hL, hR]; ring
    have hQ1 : qPoch (q ^ (-(4 * (M : ℤ) + 2))) (q ^ (4 : ℤ)) (2 * M + 3) =
        qPoch (q ^ (2 - 4 * (M : ℤ))) (q ^ (4 : ℤ)) (2 * M + 1) *
          ((1 - q ^ (-(4 * (M : ℤ) + 2))) * (1 - q ^ (4 * (M : ℤ) + 6))) := by
      rw [show 2 * M + 3 = (2 * M + 2) + 1 by omega, hqp_succ',
        show -(4 * (M : ℤ) + 2) + 4 = 2 - 4 * M by ring, hqp_succ]
      have e1 : 2 - 4 * (M : ℤ) + ((2 * M + 1 : ℕ) : ℤ) * 4 = 4 * M + 6 := by push_cast; ring
      rw [e1]; ring
    have hQ2 : qPoch (q ^ (4 : ℤ)) (q ^ (4 : ℤ)) (2 * M + 2) =
        qPoch (q ^ (4 : ℤ)) (q ^ (4 : ℤ)) (2 * M) *
          ((1 - q ^ (8 * (M : ℤ) + 4)) * (1 - q ^ (8 * (M : ℤ) + 8))) := by
      rw [show 2 * M + 2 = (2 * M + 1) + 1 by omega, hqp_succ, hqp_succ]
      have e1 : (4 : ℤ) + ((2 * M : ℕ) : ℤ) * 4 = 8 * M + 4 := by push_cast; ring
      have e2 : (4 : ℤ) + ((2 * M + 1 : ℕ) : ℤ) * 4 = 8 * M + 8 := by push_cast; ring
      rw [e1, e2]; ring
    have hQ3 : qPoch (q ^ (-(8 * (M : ℤ) + 8))) (q ^ (4 : ℤ)) (2 * M + 2) =
        qPoch (q ^ (-(8 * (M : ℤ)))) (q ^ (4 : ℤ)) (2 * M) *
          ((1 - q ^ (-(8 * (M : ℤ) + 8))) * (1 - q ^ (-(8 * (M : ℤ) + 4)))) := by
      rw [show 2 * M + 2 = (2 * M + 1) + 1 by omega, hqp_succ', hqp_succ']
      have e1 : -(8 * (M : ℤ) + 8) + 4 = -(8 * M + 4) := by ring
      have e2 : -(8 * (M : ℤ) + 4) + 4 = -(8 * M) := by ring
      rw [e1, e2]; ring
    -- Nonzero checks for the `M`-level denominators and the step factors:
    have hD_nz : ∀ (a s : ℤ) (k : ℕ),
        (∀ j < k, a + (j : ℤ) * s ≠ 0 ∧ Even (a + (j : ℤ) * s) ∧
          -(8 * (M : ℤ) + 12) ≤ a + (j : ℤ) * s ∧ a + (j : ℤ) * s ≤ 8 * (M : ℤ) + 12) →
        qPoch (q ^ a) (q ^ s) k ≠ 0 := by
      intro a s k hk
      unfold qPoch
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have h1 : q ^ a * (q ^ s) ^ j = q ^ (a + (j : ℤ) * s) := by
        rw [← zpow_natCast (q ^ s) j, ← zpow_mul, ← zpow_add₀ hq, mul_comm (j : ℤ) s]
      rw [h1]
      rcases hk j (mem_range.mp hj) with ⟨h1', h2', h3', h4'⟩
      exact hne_step _ h1' h2' h3' h4'
    -- Now split `M` even vs odd to get the exact step relation for RHS!
    rcases Nat.even_or_odd M with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · -- `M = t + t` (`r = t`, next `r' = t + 1`)
      have hr0 : (t + t + 1) / 2 = t := by omega
      have hr1 : (t + t + 1 + 1) / 2 = t + 1 := by omega
      have hR1 : (1 - q ^ (-(8 * (t : ℤ) + 2))) *
          qPoch (q ^ (-(8 * (t : ℤ) + 6))) (q ^ (-4 : ℤ)) (t + 1) =
          qPoch (q ^ (-(8 * (t : ℤ) + 2))) (q ^ (-4 : ℤ)) t *
            ((1 - q ^ (-(12 * (t : ℤ) + 2))) * (1 - q ^ (-(12 * (t : ℤ) + 6)))) := by
        rw [show -(8 * (t : ℤ) + 6) = -(8 * t + 2) + (-4) by ring, ← hqp_succ',
          hqp_succ, hqp_succ]
        have e1 : -(8 * (t : ℤ) + 2) + (t : ℤ) * (-4) = -(12 * t + 2) := by ring
        have e2 : -(8 * (t : ℤ) + 2) + ((t + 1 : ℕ) : ℤ) * (-4) = -(12 * t + 6) := by push_cast; ring
        rw [e1, e2]; ring
      have hR2 : (1 - q ^ (-(12 * (t : ℤ) + 4))) *
          qPoch (q ^ (-(16 * (t : ℤ) + 8))) (q ^ (4 : ℤ)) (t + 1) =
          qPoch (q ^ (-(16 * (t : ℤ)))) (q ^ (4 : ℤ)) t *
            ((1 - q ^ (-(16 * (t : ℤ) + 8))) * (1 - q ^ (-(16 * (t : ℤ) + 4)))) := by
        cases t with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_add, qPoch_zero, qPoch_one, one_mul]
          ring
        | succ u =>
          have h1 : qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 8))) (q ^ (4 : ℤ)) (u + 1 + 1) =
              (1 - q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 8))) * (1 - q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 4))) *
              qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ)))) (q ^ (4 : ℤ)) u := by
            rw [hqp_succ', hqp_succ']
            have e1 : -(16 * ((u + 1 : ℕ) : ℤ) + 8) + 4 = -(16 * ((u + 1 : ℕ) : ℤ) + 4) := by ring
            have e2 : -(16 * ((u + 1 : ℕ) : ℤ) + 4) + 4 = -(16 * ((u + 1 : ℕ) : ℤ)) := by ring
            rw [e1, e2]; ring
          have h2 : qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ)))) (q ^ (4 : ℤ)) (u + 1) =
              qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ)))) (q ^ (4 : ℤ)) u *
              (1 - q ^ (-(12 * ((u + 1 : ℕ) : ℤ) + 4))) := by
            rw [hqp_succ]; congr 3; push_cast; ring
          rw [h1, h2]; ring
      have hR3 : (1 - q ^ (12 * (t : ℤ) + 8)) *
          qPoch (q ^ (16 * (t : ℤ) + 12)) (q ^ (-4 : ℤ)) (t + 1) =
          qPoch (q ^ (16 * (t : ℤ) + 4)) (q ^ (-4 : ℤ)) t *
            ((1 - q ^ (16 * (t : ℤ) + 12)) * (1 - q ^ (16 * (t : ℤ) + 8))) := by
        cases t with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_add, qPoch_zero, qPoch_one, one_mul]
          ring
        | succ u =>
          have h1 : qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 12)) (q ^ (-4 : ℤ)) (u + 1 + 1) =
              (1 - q ^ (16 * ((u + 1 : ℕ) : ℤ) + 12)) * (1 - q ^ (16 * ((u + 1 : ℕ) : ℤ) + 8)) *
              qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 4)) (q ^ (-4 : ℤ)) u := by
            rw [hqp_succ', hqp_succ']
            have e1 : 16 * ((u + 1 : ℕ) : ℤ) + 12 + (-4) = 16 * ((u + 1 : ℕ) : ℤ) + 8 := by ring
            have e2 : 16 * ((u + 1 : ℕ) : ℤ) + 8 + (-4) = 16 * ((u + 1 : ℕ) : ℤ) + 4 := by ring
            rw [e1, e2]; ring
          have h2 : qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 4)) (q ^ (-4 : ℤ)) (u + 1) =
              qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 4)) (q ^ (-4 : ℤ)) u *
              (1 - q ^ (12 * ((u + 1 : ℕ) : ℤ) + 8)) := by
            rw [hqp_succ]; congr 3; push_cast; ring
          rw [h1, h2]; ring
      have hR4 : (1 - q ^ (8 * (t : ℤ) + 6)) *
          qPoch (q ^ (8 * (t : ℤ) + 10)) (q ^ (4 : ℤ)) (t + 1) =
          qPoch (q ^ (8 * (t : ℤ) + 6)) (q ^ (4 : ℤ)) t *
            ((1 - q ^ (12 * (t : ℤ) + 6)) * (1 - q ^ (12 * (t : ℤ) + 10))) := by
        rw [show 8 * (t : ℤ) + 10 = (8 * t + 6) + 4 by ring, ← hqp_succ',
          hqp_succ, hqp_succ]
        have e1 : 8 * (t : ℤ) + 6 + (t : ℤ) * 4 = 12 * t + 6 := by ring
        have e2 : 8 * (t : ℤ) + 6 + ((t + 1 : ℕ) : ℤ) * 4 = 12 * t + 10 := by push_cast; ring
        rw [e1, e2]; ring
      -- Normalize integer exponents in `ih'` and the goal, then combine!
      rw [hr0] at ih'
      rw [hr1]
      rw [hq2, hq4] at ih' ⊢
      -- Rewrite exponent casts in goal to match `hP1a..hR4`
      have norm_z : ∀ (a b : ℤ), a = b → q ^ a = q ^ b := fun _ _ h => by rw [h]
      rw [norm_z ((4 + 6 * (t + t + 1) : ℕ) : ℤ) (12 * t + 10) (by push_cast; ring),
        norm_z (-(2 + 6 * ((t + t + 1 : ℕ) : ℤ))) (-(12 * t + 8)) (by push_cast; ring),
        norm_z ((2 * (t + t + 1) + 2 : ℕ) : ℤ) (4 * t + 4) (by push_cast; ring),
        norm_z (-(6 * ((t + t + 1 : ℕ) : ℤ) + 2)) (-(12 * t + 8)) (by push_cast; ring),
        norm_z (2 - 4 * ((t + t + 1 : ℕ) : ℤ)) (-(8 * t + 2)) (by push_cast; ring),
        norm_z (-(8 * ((t + t + 1 : ℕ) : ℤ))) (-(16 * t + 8)) (by push_cast; ring),
        norm_z ((4 + 8 * (t + t + 1) : ℕ) : ℤ) (16 * t + 12) (by push_cast; ring),
        norm_z (-(2 + 4 * ((t + t + 1 : ℕ) : ℤ))) (-(8 * t + 6)) (by push_cast; ring),
        norm_z ((6 + 4 * (t + t + 1) : ℕ) : ℤ) (8 * t + 10) (by push_cast; ring),
        show 2 * (t + t + 1) + 1 = 2 * (t + t) + 3 by omega,
        show 2 * (t + t + 1) = 2 * (t + t) + 2 by omega]
      rw [norm_z ((4 + 6 * (t + t) : ℕ) : ℤ) (12 * t + 4) (by push_cast; ring),
        norm_z (-(2 + 6 * ((t + t : ℕ) : ℤ))) (-(12 * t + 2)) (by push_cast; ring),
        norm_z ((2 * (t + t) + 2 : ℕ) : ℤ) (4 * t + 2) (by push_cast; ring),
        norm_z (-(6 * ((t + t : ℕ) : ℤ) + 2)) (-(12 * t + 2)) (by push_cast; ring),
        norm_z (2 - 4 * ((t + t : ℕ) : ℤ)) (2 - 8 * t) (by push_cast; ring),
        norm_z (-(8 * ((t + t : ℕ) : ℤ))) (-(16 * t)) (by push_cast; ring),
        norm_z ((4 + 8 * (t + t) : ℕ) : ℤ) (16 * t + 4) (by push_cast; ring),
        norm_z (-(2 + 4 * ((t + t : ℕ) : ℤ))) (-(8 * t + 2)) (by push_cast; ring),
        norm_z ((6 + 4 * (t + t) : ℕ) : ℤ) (8 * t + 6) (by push_cast; ring)] at ih'
      rw [norm_z (2 * ((t + t : ℕ) : ℤ) + 2) (4 * t + 2) (by push_cast; ring)] at hP1a
      rw [norm_z (-(2 * ((t + t : ℕ) : ℤ) + 2)) (-(4 * t + 2)) (by push_cast; ring)] at hP1b
      rw [norm_z (2 * ((t + t : ℕ) : ℤ) + 2) (4 * t + 2) (by push_cast; ring),
        norm_z (2 * ((t + t : ℕ) : ℤ) + 4) (4 * t + 4) (by push_cast; ring),
        norm_z (6 * ((t + t : ℕ) : ℤ) + 4) (12 * t + 4) (by push_cast; ring),
        norm_z (6 * ((t + t : ℕ) : ℤ) + 6) (12 * t + 6) (by push_cast; ring),
        norm_z (6 * ((t + t : ℕ) : ℤ) + 8) (12 * t + 8) (by push_cast; ring)] at hP2
      rw [norm_z (-(2 * ((t + t : ℕ) : ℤ) + 2)) (-(4 * t + 2)) (by push_cast; ring),
        norm_z (-(6 * ((t + t : ℕ) : ℤ) + 8)) (-(12 * t + 8)) (by push_cast; ring),
        norm_z (-(6 * ((t + t : ℕ) : ℤ) + 6)) (-(12 * t + 6)) (by push_cast; ring),
        norm_z (-(6 * ((t + t : ℕ) : ℤ) + 4)) (-(12 * t + 4)) (by push_cast; ring),
        norm_z (-(6 * ((t + t : ℕ) : ℤ) + 2)) (-(12 * t + 2)) (by push_cast; ring)] at hP3
      rw [norm_z (-(4 * ((t + t : ℕ) : ℤ) + 2)) (-(8 * t + 2)) (by push_cast; ring),
        norm_z (2 - 4 * ((t + t : ℕ) : ℤ)) (2 - 8 * t) (by push_cast; ring),
        norm_z (4 * ((t + t : ℕ) : ℤ) + 6) (8 * t + 6) (by push_cast; ring)] at hQ1
      rw [norm_z (8 * ((t + t : ℕ) : ℤ) + 4) (16 * t + 4) (by push_cast; ring),
        norm_z (8 * ((t + t : ℕ) : ℤ) + 8) (16 * t + 8) (by push_cast; ring)] at hQ2
      rw [norm_z (-(8 * ((t + t : ℕ) : ℤ) + 8)) (-(16 * t + 8)) (by push_cast; ring),
        norm_z (-(8 * ((t + t : ℕ) : ℤ) + 4)) (-(16 * t + 4)) (by push_cast; ring),
        norm_z (-(8 * ((t + t : ℕ) : ℤ))) (-(16 * t)) (by push_cast; ring)] at hQ3
      -- Rewrite all `qPoch`s using `hP1a..hR4`, then clear denominators and close by `ih'`!
      have hc1 : 1 - q ^ (4 * (t : ℤ) + 2) ≠ 0 := hne_step _ (by omega) ⟨2 * t + 1, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc2 : 1 - q ^ (-(4 * (t : ℤ) + 2)) ≠ 0 := hne_step _ (by omega) ⟨-(2 * t + 1), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc3 : 1 - q ^ (-(8 * (t : ℤ) + 2)) ≠ 0 := hne_step _ (by omega) ⟨-(4 * t + 1), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc4 : 1 - q ^ (-(12 * (t : ℤ) + 4)) ≠ 0 := hne_step _ (by omega) ⟨-(6 * t + 2), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc5 : 1 - q ^ (12 * (t : ℤ) + 8) ≠ 0 := hne_step _ (by omega) ⟨6 * t + 4, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc6 : 1 - q ^ (8 * (t : ℤ) + 6) ≠ 0 := hne_step _ (by omega) ⟨4 * t + 3, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc7 : 1 - q ^ (-(12 * (t : ℤ) + 8)) ≠ 0 := hne_step _ (by omega) ⟨-(6 * t + 4), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc8 : 1 - q ^ (-(12 * (t : ℤ) + 2)) ≠ 0 := hne_step _ (by omega) ⟨-(6 * t + 1), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc9 : 1 - q ^ (16 * (t : ℤ) + 12) ≠ 0 := hne_step _ (by omega) ⟨8 * t + 6, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc10 : 1 - q ^ (16 * (t : ℤ) + 8) ≠ 0 := hne_step _ (by omega) ⟨8 * t + 4, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc11 : 1 - q ^ (16 * (t : ℤ) + 4) ≠ 0 := hne_step _ (by omega) ⟨8 * t + 2, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc12 : 1 - q ^ (-(16 * (t : ℤ) + 8)) ≠ 0 := hne_step _ (by omega) ⟨-(8 * t + 4), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc13 : 1 - q ^ (-(16 * (t : ℤ) + 4)) ≠ 0 := hne_step _ (by omega) ⟨-(8 * t + 2), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc14 : 1 - q ^ (12 * (t : ℤ) + 4) ≠ 0 := hne_step _ (by omega) ⟨6 * t + 2, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hd_q1 : qPoch (q ^ (2 - 8 * (t : ℤ))) (q ^ (4 : ℤ)) (2 * (t + t) + 1) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨1 - 4 * t + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_q2 : qPoch (q ^ (4 : ℤ)) (q ^ (4 : ℤ)) (2 * (t + t)) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨2 + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_q3 : qPoch (q ^ (-(16 * (t : ℤ)))) (q ^ (4 : ℤ)) (2 * (t + t)) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨-8 * t + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_r2 : qPoch (q ^ (-(16 * (t : ℤ)))) (q ^ (4 : ℤ)) t ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨-8 * t + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_r3 : qPoch (q ^ (16 * (t : ℤ) + 4)) (q ^ (-4 : ℤ)) t ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨8 * t + 2 - 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_r4 : qPoch (q ^ (8 * (t : ℤ) + 6)) (q ^ (4 : ℤ)) t ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨4 * t + 3 + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      rw [hP1a, hP1b, hQ1, hQ2, hQ3,
        hdiv_left hc1 hP2, hdiv_left hc2 hP3, hdiv_left hc3 hR1,
        hdiv_left hc4 hR2, hdiv_left hc5 hR3, hdiv_left hc6 hR4]
      -- Generalize the 10 remaining `qPoch` expressions before clearing denominators!
      generalize qPoch (q ^ (2 : ℤ)) (q ^ (2 : ℤ)) (t + t) = gP1a at ih' ⊢
      generalize qPoch (q ^ (-2 : ℤ)) (q ^ (-2 : ℤ)) (t + t) = gP1b at ih' ⊢
      generalize qPoch (q ^ (4 * (t : ℤ) + 2)) (q ^ (2 : ℤ)) (2 * (t + t) + 1) = gP2 at ih' ⊢
      generalize qPoch (q ^ (-(12 * (t : ℤ) + 2))) (q ^ (2 : ℤ)) (2 * (t + t) + 1) = gP3 at ih' ⊢
      generalize qPoch (q ^ (2 - 8 * (t : ℤ))) (q ^ (4 : ℤ)) (2 * (t + t) + 1) = gQ1 at ih' hd_q1 ⊢
      generalize qPoch (q ^ (4 : ℤ)) (q ^ (4 : ℤ)) (2 * (t + t)) = gQ2 at ih' hd_q2 ⊢
      generalize qPoch (q ^ (-(16 * (t : ℤ)))) (q ^ (4 : ℤ)) (2 * (t + t)) = gQ3 at ih' hd_q3 ⊢
      generalize qPoch (q ^ (-(8 * (t : ℤ) + 2))) (q ^ (-4 : ℤ)) t = gR1 at ih' ⊢
      generalize qPoch (q ^ (-(16 * (t : ℤ)))) (q ^ (4 : ℤ)) t = gR2 at ih' hd_r2 ⊢
      generalize qPoch (q ^ (16 * (t : ℤ) + 4)) (q ^ (-4 : ℤ)) t = gR3 at ih' hd_r3 ⊢
      generalize qPoch (q ^ (8 * (t : ℤ) + 6)) (q ^ (4 : ℤ)) t = gR4 at ih' hd_r4 ⊢
      have hfac :
          (-(1 - q ^ (12 * (t : ℤ) + 10)) / (1 - q ^ (-(12 * (t : ℤ) + 8))) *
            (gP1a * (1 - q ^ (4 * (t : ℤ) + 2)) * (gP1b * (1 - q ^ (-(4 * (t : ℤ) + 2)))) *
              (gP2 * ((1 - q ^ (12 * (t : ℤ) + 4)) * (1 - q ^ (12 * (t : ℤ) + 6)) * (1 - q ^ (12 * (t : ℤ) + 8))) /
                (1 - q ^ (4 * (t : ℤ) + 2))) *
              (gP3 * ((1 - q ^ (-(12 * (t : ℤ) + 8))) * (1 - q ^ (-(12 * (t : ℤ) + 6))) * (1 - q ^ (-(12 * (t : ℤ) + 4)))) /
                (1 - q ^ (-(4 * (t : ℤ) + 2))))) /
            (gQ1 * ((1 - q ^ (-(8 * (t : ℤ) + 2))) * (1 - q ^ (8 * (t : ℤ) + 6))) *
              (gQ2 * ((1 - q ^ (16 * (t : ℤ) + 4)) * (1 - q ^ (16 * (t : ℤ) + 8)))) *
              (gQ3 * ((1 - q ^ (-(16 * (t : ℤ) + 8))) * (1 - q ^ (-(16 * (t : ℤ) + 4)))))) =
          (-(1 - q ^ (12 * (t : ℤ) + 4)) / (1 - q ^ (-(12 * (t : ℤ) + 2))) *
            (gP1a * gP1b * gP2 * gP3) / (gQ1 * gQ2 * gQ3)) *
          ((1 - q ^ (12 * (t : ℤ) + 10)) * (1 - q ^ (-(12 * (t : ℤ) + 2))) *
            (1 - q ^ (12 * (t : ℤ) + 6)) * (1 - q ^ (12 * (t : ℤ) + 8)) *
            (1 - q ^ (-(12 * (t : ℤ) + 6))) * (1 - q ^ (-(12 * (t : ℤ) + 4))) /
            ((1 - q ^ (-(8 * (t : ℤ) + 2))) * (1 - q ^ (8 * (t : ℤ) + 6)) *
              (1 - q ^ (16 * (t : ℤ) + 4)) * (1 - q ^ (16 * (t : ℤ) + 8)) *
              (1 - q ^ (-(16 * (t : ℤ) + 8))) * (1 - q ^ (-(16 * (t : ℤ) + 4)))))) := by
        field_simp [hc1, hc2, hc3, hc6, hc7, hc8, hc10, hc11, hc12, hc13, hc14, hd_q1, hd_q2, hd_q3]
      rw [hfac, ih']
      field_simp [hc3, hc4, hc5, hc6, hc9, hc10, hc11, hc12, hc13, hd_r2, hd_r3, hd_r4]
    · -- `M = 2 * t + 1` (`r = t + 1`, next `r' = t + 1`)
      have hr0 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have hr1 : (2 * t + 1 + 1 + 1) / 2 = t + 1 := by omega
      have hR1 : (1 - q ^ (-(8 * (t : ℤ) + 6))) *
          qPoch (q ^ (-(8 * (t : ℤ) + 10))) (q ^ (-4 : ℤ)) (t + 1) =
          qPoch (q ^ (-(8 * (t : ℤ) + 6))) (q ^ (-4 : ℤ)) (t + 1) *
            (1 - q ^ (-(12 * (t : ℤ) + 10))) := by
        rw [show -(8 * (t : ℤ) + 10) = -(8 * t + 6) + (-4) by ring, ← hqp_succ', hqp_succ]
        congr 3; push_cast; ring
      have hR2 : (1 - q ^ (-(12 * (t : ℤ) + 12))) * (1 - q ^ (-(12 * (t : ℤ) + 8))) *
          qPoch (q ^ (-(16 * (t : ℤ) + 16))) (q ^ (4 : ℤ)) (t + 1) =
          qPoch (q ^ (-(16 * (t : ℤ) + 8))) (q ^ (4 : ℤ)) (t + 1) *
            ((1 - q ^ (-(16 * (t : ℤ) + 16))) * (1 - q ^ (-(16 * (t : ℤ) + 12)))) := by
        cases t with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_add, qPoch_one]
          ring
        | succ u =>
          have h1 : qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 16))) (q ^ (4 : ℤ)) (u + 1 + 1) =
              (1 - q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 16))) * (1 - q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 12))) *
              qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 8))) (q ^ (4 : ℤ)) u := by
            rw [hqp_succ', hqp_succ']
            have e1 : -(16 * ((u + 1 : ℕ) : ℤ) + 16) + 4 = -(16 * ((u + 1 : ℕ) : ℤ) + 12) := by ring
            have e2 : -(16 * ((u + 1 : ℕ) : ℤ) + 12) + 4 = -(16 * ((u + 1 : ℕ) : ℤ) + 8) := by ring
            rw [e1, e2]; ring
          have h2 : qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 8))) (q ^ (4 : ℤ)) (u + 1 + 1) =
              qPoch (q ^ (-(16 * ((u + 1 : ℕ) : ℤ) + 8))) (q ^ (4 : ℤ)) u *
              (1 - q ^ (-(12 * ((u + 1 : ℕ) : ℤ) + 12))) * (1 - q ^ (-(12 * ((u + 1 : ℕ) : ℤ) + 8))) := by
            rw [hqp_succ, hqp_succ]
            have e1 : -(16 * ((u + 1 : ℕ) : ℤ) + 8) + (u : ℤ) * 4 = -(12 * ((u + 1 : ℕ) : ℤ) + 12) := by push_cast; ring
            have e2 : -(16 * ((u + 1 : ℕ) : ℤ) + 8) + ((u + 1 : ℕ) : ℤ) * 4 = -(12 * ((u + 1 : ℕ) : ℤ) + 8) := by push_cast; ring
            rw [e1, e2]
          rw [h1, h2]; ring
      have hR3 : (1 - q ^ (12 * (t : ℤ) + 16)) * (1 - q ^ (12 * (t : ℤ) + 12)) *
          qPoch (q ^ (16 * (t : ℤ) + 20)) (q ^ (-4 : ℤ)) (t + 1) =
          qPoch (q ^ (16 * (t : ℤ) + 12)) (q ^ (-4 : ℤ)) (t + 1) *
            ((1 - q ^ (16 * (t : ℤ) + 20)) * (1 - q ^ (16 * (t : ℤ) + 16))) := by
        cases t with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_add, qPoch_one]
          ring
        | succ u =>
          have h1 : qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 20)) (q ^ (-4 : ℤ)) (u + 1 + 1) =
              (1 - q ^ (16 * ((u + 1 : ℕ) : ℤ) + 20)) * (1 - q ^ (16 * ((u + 1 : ℕ) : ℤ) + 16)) *
              qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 12)) (q ^ (-4 : ℤ)) u := by
            rw [hqp_succ', hqp_succ']
            have e1 : 16 * ((u + 1 : ℕ) : ℤ) + 20 + (-4) = 16 * ((u + 1 : ℕ) : ℤ) + 16 := by ring
            have e2 : 16 * ((u + 1 : ℕ) : ℤ) + 16 + (-4) = 16 * ((u + 1 : ℕ) : ℤ) + 12 := by ring
            rw [e1, e2]; ring
          have h2 : qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 12)) (q ^ (-4 : ℤ)) (u + 1 + 1) =
              qPoch (q ^ (16 * ((u + 1 : ℕ) : ℤ) + 12)) (q ^ (-4 : ℤ)) u *
              (1 - q ^ (12 * ((u + 1 : ℕ) : ℤ) + 16)) * (1 - q ^ (12 * ((u + 1 : ℕ) : ℤ) + 12)) := by
            rw [hqp_succ, hqp_succ]
            have e1 : 16 * ((u + 1 : ℕ) : ℤ) + 12 + (u : ℤ) * (-4) = 12 * ((u + 1 : ℕ) : ℤ) + 16 := by push_cast; ring
            have e2 : 16 * ((u + 1 : ℕ) : ℤ) + 12 + ((u + 1 : ℕ) : ℤ) * (-4) = 12 * ((u + 1 : ℕ) : ℤ) + 12 := by push_cast; ring
            rw [e1, e2]
          rw [h1, h2]; ring
      have hR4 : (1 - q ^ (8 * (t : ℤ) + 10)) *
          qPoch (q ^ (8 * (t : ℤ) + 14)) (q ^ (4 : ℤ)) (t + 1) =
          qPoch (q ^ (8 * (t : ℤ) + 10)) (q ^ (4 : ℤ)) (t + 1) *
            (1 - q ^ (12 * (t : ℤ) + 14)) := by
        rw [show 8 * (t : ℤ) + 14 = (8 * t + 10) + 4 by ring, ← hqp_succ', hqp_succ]
        congr 3; push_cast; ring
      rw [hr0] at ih'
      rw [hr1]
      rw [hq2, hq4] at ih' ⊢
      have norm_z : ∀ (a b : ℤ), a = b → q ^ a = q ^ b := fun _ _ h => by rw [h]
      rw [norm_z ((4 + 6 * (2 * t + 1 + 1) : ℕ) : ℤ) (12 * t + 16) (by push_cast; ring),
        norm_z (-(2 + 6 * ((2 * t + 1 + 1 : ℕ) : ℤ))) (-(12 * t + 14)) (by push_cast; ring),
        norm_z ((2 * (2 * t + 1 + 1) + 2 : ℕ) : ℤ) (4 * t + 6) (by push_cast; ring),
        norm_z (-(6 * ((2 * t + 1 + 1 : ℕ) : ℤ) + 2)) (-(12 * t + 14)) (by push_cast; ring),
        norm_z (2 - 4 * ((2 * t + 1 + 1 : ℕ) : ℤ)) (-(8 * t + 6)) (by push_cast; ring),
        norm_z (-(8 * ((2 * t + 1 + 1 : ℕ) : ℤ))) (-(16 * t + 16)) (by push_cast; ring),
        norm_z ((4 + 8 * (2 * t + 1 + 1) : ℕ) : ℤ) (16 * t + 20) (by push_cast; ring),
        norm_z (-(2 + 4 * ((2 * t + 1 + 1 : ℕ) : ℤ))) (-(8 * t + 10)) (by push_cast; ring),
        norm_z ((6 + 4 * (2 * t + 1 + 1) : ℕ) : ℤ) (8 * t + 14) (by push_cast; ring),
        show 2 * (2 * t + 1 + 1) + 1 = 2 * (2 * t + 1) + 3 by omega,
        show 2 * (2 * t + 1 + 1) = 2 * (2 * t + 1) + 2 by omega]
      rw [norm_z ((4 + 6 * (2 * t + 1) : ℕ) : ℤ) (12 * t + 10) (by push_cast; ring),
        norm_z (-(2 + 6 * ((2 * t + 1 : ℕ) : ℤ))) (-(12 * t + 8)) (by push_cast; ring),
        norm_z ((2 * (2 * t + 1) + 2 : ℕ) : ℤ) (4 * t + 4) (by push_cast; ring),
        norm_z (-(6 * ((2 * t + 1 : ℕ) : ℤ) + 2)) (-(12 * t + 8)) (by push_cast; ring),
        norm_z (2 - 4 * ((2 * t + 1 : ℕ) : ℤ)) (-(8 * t + 2)) (by push_cast; ring),
        norm_z (-(8 * ((2 * t + 1 : ℕ) : ℤ))) (-(16 * t + 8)) (by push_cast; ring),
        norm_z ((4 + 8 * (2 * t + 1) : ℕ) : ℤ) (16 * t + 12) (by push_cast; ring),
        norm_z (-(2 + 4 * ((2 * t + 1 : ℕ) : ℤ))) (-(8 * t + 6)) (by push_cast; ring),
        norm_z ((6 + 4 * (2 * t + 1) : ℕ) : ℤ) (8 * t + 10) (by push_cast; ring)] at ih'
      rw [norm_z (2 * ((2 * t + 1 : ℕ) : ℤ) + 2) (4 * t + 4) (by push_cast; ring)] at hP1a
      rw [norm_z (-(2 * ((2 * t + 1 : ℕ) : ℤ) + 2)) (-(4 * t + 4)) (by push_cast; ring)] at hP1b
      rw [norm_z (2 * ((2 * t + 1 : ℕ) : ℤ) + 2) (4 * t + 4) (by push_cast; ring),
        norm_z (2 * ((2 * t + 1 : ℕ) : ℤ) + 4) (4 * t + 6) (by push_cast; ring),
        norm_z (6 * ((2 * t + 1 : ℕ) : ℤ) + 4) (12 * t + 10) (by push_cast; ring),
        norm_z (6 * ((2 * t + 1 : ℕ) : ℤ) + 6) (12 * t + 12) (by push_cast; ring),
        norm_z (6 * ((2 * t + 1 : ℕ) : ℤ) + 8) (12 * t + 14) (by push_cast; ring)] at hP2
      rw [norm_z (-(2 * ((2 * t + 1 : ℕ) : ℤ) + 2)) (-(4 * t + 4)) (by push_cast; ring),
        norm_z (-(6 * ((2 * t + 1 : ℕ) : ℤ) + 8)) (-(12 * t + 14)) (by push_cast; ring),
        norm_z (-(6 * ((2 * t + 1 : ℕ) : ℤ) + 6)) (-(12 * t + 12)) (by push_cast; ring),
        norm_z (-(6 * ((2 * t + 1 : ℕ) : ℤ) + 4)) (-(12 * t + 10)) (by push_cast; ring),
        norm_z (-(6 * ((2 * t + 1 : ℕ) : ℤ) + 2)) (-(12 * t + 8)) (by push_cast; ring)] at hP3
      rw [norm_z (-(4 * ((2 * t + 1 : ℕ) : ℤ) + 2)) (-(8 * t + 6)) (by push_cast; ring),
        norm_z (2 - 4 * ((2 * t + 1 : ℕ) : ℤ)) (-(8 * t + 2)) (by push_cast; ring),
        norm_z (4 * ((2 * t + 1 : ℕ) : ℤ) + 6) (8 * t + 10) (by push_cast; ring)] at hQ1
      rw [norm_z (8 * ((2 * t + 1 : ℕ) : ℤ) + 4) (16 * t + 12) (by push_cast; ring),
        norm_z (8 * ((2 * t + 1 : ℕ) : ℤ) + 8) (16 * t + 16) (by push_cast; ring)] at hQ2
      rw [norm_z (-(8 * ((2 * t + 1 : ℕ) : ℤ) + 8)) (-(16 * t + 16)) (by push_cast; ring),
        norm_z (-(8 * ((2 * t + 1 : ℕ) : ℤ) + 4)) (-(16 * t + 12)) (by push_cast; ring),
        norm_z (-(8 * ((2 * t + 1 : ℕ) : ℤ))) (-(16 * t + 8)) (by push_cast; ring)] at hQ3
      have hc1 : 1 - q ^ (4 * (t : ℤ) + 4) ≠ 0 := hne_step _ (by omega) ⟨2 * t + 2, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc2 : 1 - q ^ (-(4 * (t : ℤ) + 4)) ≠ 0 := hne_step _ (by omega) ⟨-(2 * t + 2), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc3 : 1 - q ^ (-(8 * (t : ℤ) + 6)) ≠ 0 := hne_step _ (by omega) ⟨-(4 * t + 3), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc4a : 1 - q ^ (-(12 * (t : ℤ) + 12)) ≠ 0 := hne_step _ (by omega) ⟨-(6 * t + 6), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc4b : 1 - q ^ (-(12 * (t : ℤ) + 8)) ≠ 0 := hne_step _ (by omega) ⟨-(6 * t + 4), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc5a : 1 - q ^ (12 * (t : ℤ) + 16) ≠ 0 := hne_step _ (by omega) ⟨6 * t + 8, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc5b : 1 - q ^ (12 * (t : ℤ) + 12) ≠ 0 := hne_step _ (by omega) ⟨6 * t + 6, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc6 : 1 - q ^ (8 * (t : ℤ) + 10) ≠ 0 := hne_step _ (by omega) ⟨4 * t + 5, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc7 : 1 - q ^ (-(12 * (t : ℤ) + 14)) ≠ 0 := hne_step _ (by omega) ⟨-(6 * t + 7), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc9 : 1 - q ^ (16 * (t : ℤ) + 20) ≠ 0 := hne_step _ (by omega) ⟨8 * t + 10, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc10 : 1 - q ^ (16 * (t : ℤ) + 16) ≠ 0 := hne_step _ (by omega) ⟨8 * t + 8, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc11 : 1 - q ^ (16 * (t : ℤ) + 12) ≠ 0 := hne_step _ (by omega) ⟨8 * t + 6, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc12 : 1 - q ^ (-(16 * (t : ℤ) + 16)) ≠ 0 := hne_step _ (by omega) ⟨-(8 * t + 8), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc13 : 1 - q ^ (-(16 * (t : ℤ) + 12)) ≠ 0 := hne_step _ (by omega) ⟨-(8 * t + 6), by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hc14 : 1 - q ^ (12 * (t : ℤ) + 10) ≠ 0 := hne_step _ (by omega) ⟨6 * t + 5, by ring⟩ (by push_cast; omega) (by push_cast; omega)
      have hd_q1 : qPoch (q ^ (-(8 * (t : ℤ) + 2))) (q ^ (4 : ℤ)) (2 * (2 * t + 1) + 1) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨-(4 * t + 1) + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_q2 : qPoch (q ^ (4 : ℤ)) (q ^ (4 : ℤ)) (2 * (2 * t + 1)) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨2 + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_q3 : qPoch (q ^ (-(16 * (t : ℤ) + 8))) (q ^ (4 : ℤ)) (2 * (2 * t + 1)) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨-(8 * t + 4) + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_r2 : qPoch (q ^ (-(16 * (t : ℤ) + 8))) (q ^ (4 : ℤ)) (t + 1) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨-(8 * t + 4) + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_r3 : qPoch (q ^ (16 * (t : ℤ) + 12)) (q ^ (-4 : ℤ)) (t + 1) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨8 * t + 6 - 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      have hd_r4 : qPoch (q ^ (8 * (t : ℤ) + 10)) (q ^ (4 : ℤ)) (t + 1) ≠ 0 :=
        hD_nz _ _ _ fun j hj => ⟨by omega, ⟨4 * t + 5 + 2 * j, by ring⟩, by push_cast; omega, by push_cast; omega⟩
      rw [hP1a, hP1b, hQ1, hQ2, hQ3,
        hdiv_left hc1 hP2, hdiv_left hc2 hP3, hdiv_left hc3 hR1,
        hdiv_left (mul_ne_zero hc4a hc4b) hR2, hdiv_left (mul_ne_zero hc5a hc5b) hR3,
        hdiv_left hc6 hR4]
      generalize qPoch (q ^ (2 : ℤ)) (q ^ (2 : ℤ)) (2 * t + 1) = gP1a at ih' ⊢
      generalize qPoch (q ^ (-2 : ℤ)) (q ^ (-2 : ℤ)) (2 * t + 1) = gP1b at ih' ⊢
      generalize qPoch (q ^ (4 * (t : ℤ) + 4)) (q ^ (2 : ℤ)) (2 * (2 * t + 1) + 1) = gP2 at ih' ⊢
      generalize qPoch (q ^ (-(12 * (t : ℤ) + 8))) (q ^ (2 : ℤ)) (2 * (2 * t + 1) + 1) = gP3 at ih' ⊢
      generalize qPoch (q ^ (-(8 * (t : ℤ) + 2))) (q ^ (4 : ℤ)) (2 * (2 * t + 1) + 1) = gQ1 at ih' hd_q1 ⊢
      generalize qPoch (q ^ (4 : ℤ)) (q ^ (4 : ℤ)) (2 * (2 * t + 1)) = gQ2 at ih' hd_q2 ⊢
      generalize qPoch (q ^ (-(16 * (t : ℤ) + 8))) (q ^ (4 : ℤ)) (2 * (2 * t + 1)) = gQ3 at ih' hd_q3 ⊢
      generalize qPoch (q ^ (-(8 * (t : ℤ) + 6))) (q ^ (-4 : ℤ)) (t + 1) = gR1 at ih' ⊢
      generalize qPoch (q ^ (-(16 * (t : ℤ) + 8))) (q ^ (4 : ℤ)) (t + 1) = gR2 at ih' hd_r2 ⊢
      generalize qPoch (q ^ (16 * (t : ℤ) + 12)) (q ^ (-4 : ℤ)) (t + 1) = gR3 at ih' hd_r3 ⊢
      generalize qPoch (q ^ (8 * (t : ℤ) + 10)) (q ^ (4 : ℤ)) (t + 1) = gR4 at ih' hd_r4 ⊢
      have hfac :
          (-(1 - q ^ (12 * (t : ℤ) + 16)) / (1 - q ^ (-(12 * (t : ℤ) + 14))) *
            (gP1a * (1 - q ^ (4 * (t : ℤ) + 4)) * (gP1b * (1 - q ^ (-(4 * (t : ℤ) + 4)))) *
              (gP2 * ((1 - q ^ (12 * (t : ℤ) + 10)) * (1 - q ^ (12 * (t : ℤ) + 12)) * (1 - q ^ (12 * (t : ℤ) + 14))) /
                (1 - q ^ (4 * (t : ℤ) + 4))) *
              (gP3 * ((1 - q ^ (-(12 * (t : ℤ) + 14))) * (1 - q ^ (-(12 * (t : ℤ) + 12))) * (1 - q ^ (-(12 * (t : ℤ) + 10)))) /
                (1 - q ^ (-(4 * (t : ℤ) + 4))))) /
            (gQ1 * ((1 - q ^ (-(8 * (t : ℤ) + 6))) * (1 - q ^ (8 * (t : ℤ) + 10))) *
              (gQ2 * ((1 - q ^ (16 * (t : ℤ) + 12)) * (1 - q ^ (16 * (t : ℤ) + 16)))) *
              (gQ3 * ((1 - q ^ (-(16 * (t : ℤ) + 16))) * (1 - q ^ (-(16 * (t : ℤ) + 12)))))) =
          (-(1 - q ^ (12 * (t : ℤ) + 10)) / (1 - q ^ (-(12 * (t : ℤ) + 8))) *
            (gP1a * gP1b * gP2 * gP3) / (gQ1 * gQ2 * gQ3)) *
          ((1 - q ^ (12 * (t : ℤ) + 16)) * (1 - q ^ (-(12 * (t : ℤ) + 8))) *
            (1 - q ^ (12 * (t : ℤ) + 12)) * (1 - q ^ (12 * (t : ℤ) + 14)) *
            (1 - q ^ (-(12 * (t : ℤ) + 12))) * (1 - q ^ (-(12 * (t : ℤ) + 10))) /
            ((1 - q ^ (-(8 * (t : ℤ) + 6))) * (1 - q ^ (8 * (t : ℤ) + 10)) *
              (1 - q ^ (16 * (t : ℤ) + 12)) * (1 - q ^ (16 * (t : ℤ) + 16)) *
              (1 - q ^ (-(16 * (t : ℤ) + 16))) * (1 - q ^ (-(16 * (t : ℤ) + 12)))))) := by
        field_simp [hc1, hc2, hc3, hc4b, hc6, hc7, hc10, hc11, hc12, hc13, hc14, hd_q1, hd_q2, hd_q3]
      rw [hfac, ih']
      field_simp [hc3, hc4a, hc4b, hc5a, hc5b, hc6, hc9, hc10, hc11, hc12, hc13, hd_r2, hd_r3, hd_r4]

/-- Linear factor `linE e = (1 + q^(2*e)) - q^e * x` in `ℚ[q][x]`. -/
noncomputable def linE (e : ℕ) : Polynomial (Polynomial ℚ) :=
  C (1 + (X : Polynomial ℚ) ^ (2 * e)) - C ((X : Polynomial ℚ) ^ e) * X

lemma evalAtQ_linE (ζ : ℂ) (e : ℕ) :
    evalAtQ ζ (linE e) = C (1 + ζ ^ (2 * e)) - C (ζ ^ e) * X := by
  unfold linE
  rw [evalAtQ_sub, evalAtQ_mul, evalAtQ_C, evalAtQ_C, evalAtQ_X]
  simp

lemma eval_linE_add_inv {ζ u : ℂ} (hu : u ≠ 0) (e : ℕ) :
    (evalAtQ ζ (linE e)).eval (u + u⁻¹) = (1 - u * ζ ^ e) * (1 - u⁻¹ * ζ ^ e) := by
  rw [evalAtQ_linE, eval_sub, eval_C, eval_mul, eval_C, eval_X]
  have h2 : ζ ^ (2 * e) = (ζ ^ e) ^ 2 := by ring
  rw [h2]; field_simp [hu]; ring

lemma deriv_evalAtQ_linE (ζ x : ℂ) (e : ℕ) :
    (evalAtQ ζ (linE e)).derivative.eval x = -(ζ ^ e) := by
  rw [evalAtQ_linE, derivative_sub, derivative_C, derivative_mul, derivative_C, zero_mul,
    zero_add, derivative_X, mul_one, zero_sub, eval_neg, eval_C]

lemma eval_derivQAt_linE {ζ u : ℂ} (hζ : ζ ≠ 0) (hu : u ≠ 0) (e : ℕ)
    (he : ζ ^ e = u ∨ ζ ^ e = u⁻¹) :
    (derivQAt ζ (linE e)).eval (u + u⁻¹) = (e : ℂ) * ζ⁻¹ * (ζ ^ (2 * e) - 1) := by
  unfold linE
  rw [derivQAt_sub, derivQAt_mul, derivQAt_C, derivQAt_C, derivQAt_X, mul_zero, add_zero,
    evalAtQ_X, eval_sub, eval_C, eval_mul, eval_C, eval_X]
  simp only [derivative_add, derivative_one, zero_add, derivative_X_pow, map_mul, map_natCast,
    map_pow, aeval_X]
  cases e with
  | zero => simp
  | succ m =>
    have h1 : ζ ^ (2 * (m + 1) - 1) = ζ ^ (2 * (m + 1)) * ζ⁻¹ := by
      apply mul_right_cancel₀ hζ
      rw [mul_assoc, inv_mul_cancel₀ hζ, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2 : ζ ^ m = ζ ^ (m + 1) * ζ⁻¹ := by
      apply mul_right_cancel₀ hζ
      rw [mul_assoc, inv_mul_cancel₀ hζ, mul_one, ← pow_succ]
    simp only [Nat.add_sub_cancel]
    rw [h1, h2]
    rcases he with h | h
    · have h2e : ζ ^ (2 * (m + 1)) = u ^ 2 := by
        rw [show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, h]
      rw [h2e, h]
      push_cast; field_simp [hu]; ring
    · have h2e : ζ ^ (2 * (m + 1)) = (u⁻¹) ^ 2 := by
        rw [show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, h]
      rw [h2e, h]
      push_cast; field_simp [hu]; ring

/-- Mixed partial coefficient for `linE e₁ * linE e₂` when `ζ^e₁ = u` and `ζ^e₂ = u⁻¹`. -/
lemma linE_mixed_coeff {ζ u : ℂ} (hζ : ζ ≠ 0) (hu : u ≠ 0) {e₁ e₂ : ℕ}
    (h1 : ζ ^ e₁ = u) (h2 : ζ ^ e₂ = u⁻¹) :
    (derivQAt ζ (linE e₁)).eval (u + u⁻¹) * (evalAtQ ζ (linE e₂)).derivative.eval (u + u⁻¹) +
    (evalAtQ ζ (linE e₁)).derivative.eval (u + u⁻¹) * (derivQAt ζ (linE e₂)).eval (u + u⁻¹) =
    ((e₂ : ℂ) - (e₁ : ℂ)) * ζ⁻¹ * (u - u⁻¹) := by
  rw [eval_derivQAt_linE hζ hu e₁ (Or.inl h1), eval_derivQAt_linE hζ hu e₂ (Or.inr h2),
    deriv_evalAtQ_linE, deriv_evalAtQ_linE]
  have h1' : ζ ^ (2 * e₁) = u ^ 2 := by rw [mul_comm, pow_mul, h1]
  have h2' : ζ ^ (2 * e₂) = (u⁻¹) ^ 2 := by rw [mul_comm, pow_mul, h2]
  rw [h1, h2, h1', h2']
  field_simp [hu]; ring

/-- Helper: `1 - ζ^k ≠ 0` whenever `k ≠ 0`, `Even k`, `|k| < 2 * n`, and `ζ` is a primitive
`n`-th root of unity with `n` odd. -/
lemma one_sub_zpow_ne_zero_of_even {ζ : ℂ} {n : ℕ} (hn_odd : n % 2 = 1)
    (hprim : IsPrimitiveRoot ζ n) {k : ℤ} (hk0 : k ≠ 0) (hke : Even k)
    (hkl : -(2 * (n : ℤ)) < k) (hku : k < 2 * (n : ℤ)) : 1 - ζ ^ k ≠ 0 := by
  have hn0 : 0 < n := by omega
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  intro hz
  have h1 : ζ ^ k = 1 := (sub_eq_zero.mp hz).symm
  have hdvd : (n : ℤ) ∣ k := by
    cases k with
    | ofNat m =>
      change ζ ^ (m : ℤ) = 1 at h1
      rw [zpow_natCast] at h1
      exact Int.natCast_dvd_natCast.mpr (hprim.dvd_of_pow_eq_one m h1)
    | negSucc m =>
      rw [zpow_negSucc, inv_eq_one] at h1
      have hnat : n ∣ m + 1 := hprim.dvd_of_pow_eq_one (m + 1) h1
      rcases hnat with ⟨t, ht⟩
      have ht' : ((m + 1 : ℕ) : ℤ) = (n : ℤ) * (t : ℤ) := by exact_mod_cast ht
      refine ⟨-(t : ℤ), ?_⟩
      rw [Int.negSucc_eq]
      push_cast at ht'
      linarith
  rcases hke with ⟨a, rfl⟩
  rcases hdvd with ⟨t, ht⟩
  have h2t : (2 : ℤ) ∣ t := by
    have hcop : IsCoprime (2 : ℤ) (n : ℤ) := by
      have h2n : Nat.Coprime 2 n := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hn_odd)
      exact Nat.isCoprime_iff_coprime.mpr h2n
    have hd2 : (2 : ℤ) ∣ (n : ℤ) * t := ⟨a, by omega⟩
    exact hcop.dvd_of_dvd_mul_left hd2
  rcases h2t with ⟨s, rfl⟩
  have hs0 : s = 0 := by nlinarith
  subst hs0
  simp at ht
  omega

set_option maxHeartbeats 1600000 in
/-- **L-part of Lemma 3.2:**
For every `(n + 3) / 4 ≤ j ≤ (n - 1) / 2`, `(X - C (ζ^(4*j) + (ζ^(4*j))⁻¹))^2` divides
`derivQAt ζ (N_L n)`. -/
theorem X_sub_C_sq_dvd_derivQAt_N_L {n j : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1)
    (hj1 : (n + 3) / 4 ≤ j) (hj2 : j ≤ (n - 1) / 2) :
    (X - C ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j) +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j))⁻¹)) ^ 2 ∣
      derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) (N_L n) := by
  have hn0 : 0 < n := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hNL0 := evalAtQ_N_L_eq_zero hn1 hn4
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0.ne'
  generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hprim hNL0 ⊢
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn0.ne'
  have hζ1 : ζ ≠ 1 := hprim.ne_one hn1
  set H : ℕ := (n - 1) / 2
  set M : ℕ := H - j
  set t0 : ℕ := (4 * j - n - 1) / 2
  set t1 : ℕ := n - j + M
  set u : ℂ := ζ ^ (4 * j)
  set xj : ℂ := u + u⁻¹
  have hu_ne : u ≠ 0 := pow_ne_zero (4 * j) hζ_ne
  have h2H1 : 2 * H + 1 = n := by omega
  have h2M2j : 2 * M + 2 * j = n - 1 := by omega
  have h4M : 4 * M ≤ n - 5 := by omega
  have ht0_eq : 1 + 2 * t0 = 4 * j - n := by omega
  have ht0_lt : t0 < j := by omega
  have ht1_eq : 1 + 2 * t1 = 3 * n - 4 * j := by omega
  have ht1_lt : t1 < n := by omega
  have ht0_lt_t1 : t0 < t1 := by omega
  -- Key `ζ`-power congruences:
  have hpow_t0 : ζ ^ (1 + 2 * t0) = u := by
    rw [ht0_eq]
    apply mul_right_cancel₀ (pow_ne_zero n hζ_ne)
    rw [← pow_add, Nat.sub_add_cancel (by omega), hζn, mul_one]
  have hpow_t1 : ζ ^ (1 + 2 * t1) = u⁻¹ := by
    rw [ht1_eq]
    apply mul_right_cancel₀ (pow_ne_zero (4 * j) hζ_ne)
    rw [inv_mul_cancel₀ hu_ne, ← pow_add, Nat.sub_add_cancel (by omega),
      mul_comm 3 n, pow_mul, hζn, one_pow]
  have hpow_nj : ζ ^ (4 * (n - j)) = u⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * j) hζ_ne)
    rw [inv_mul_cancel₀ hu_ne, ← pow_add, show 4 * (n - j) + 4 * j = n * 4 by omega,
      pow_mul, hζn, one_pow]
  have hlin_0_j : (evalAtQ ζ (linE (4 * j))).eval xj = 0 := by
    rw [eval_linE_add_inv hu_ne]
    change (1 - u * u) * (1 - u⁻¹ * u) = 0
    rw [inv_mul_cancel₀ hu_ne, sub_self, mul_zero]
  have hlin_0_nj : (evalAtQ ζ (linE (4 * (n - j)))).eval xj = 0 := by
    rw [eval_linE_add_inv hu_ne, hpow_nj, mul_inv_cancel₀ hu_ne, sub_self, zero_mul]
  have hlin_0_t0 : (evalAtQ ζ (linE (1 + 2 * t0))).eval xj = 0 := by
    rw [eval_linE_add_inv hu_ne, hpow_t0, inv_mul_cancel₀ hu_ne, sub_self, mul_zero]
  have hlin_0_t1 : (evalAtQ ζ (linE (1 + 2 * t1))).eval xj = 0 := by
    rw [eval_linE_add_inv hu_ne, hpow_t1, mul_inv_cancel₀ hu_ne, sub_self, zero_mul]
  have h1Xn_0 : (evalAtQ ζ (C (1 - (X : Polynomial ℚ) ^ n))).eval xj = 0 := by
    rw [evalAtQ_C, eval_C]; simp [hζn]
  -- Helper: extract a factor from `symPoch 1 2 k` or `tailD n k`!
  have hsym_extract : ∀ {k idx : ℕ}, idx ∈ range k →
      symPoch 1 2 k = linE (1 + 2 * idx) *
        ∏ i ∈ (range k).erase idx, linE (1 + 2 * i) := by
    intro k idx hidx
    unfold symPoch linE
    exact (Finset.mul_prod_erase (range k) (fun i =>
      C (1 + (X : Polynomial ℚ) ^ (2 * (1 + 2 * i))) - C ((X : Polynomial ℚ) ^ (1 + 2 * i)) * X)
      hidx).symm
  have htailD_extract : ∀ {k idx : ℕ}, idx ∈ Finset.Ico k (n - 1) →
      tailD n k = linE (4 * (idx + 1)) *
        ∏ i ∈ (Finset.Ico k (n - 1)).erase idx, linE (4 * (i + 1)) := by
    intro k idx hidx
    unfold tailD linE
    have h8 : ∀ i, 2 * (4 * (i + 1)) = 8 * (i + 1) := fun i => by ring
    simp only [h8]
    exact (Finset.mul_prod_erase (Finset.Ico k (n - 1)) (fun i =>
      C (1 + (X : Polynomial ℚ) ^ (8 * (i + 1))) - C ((X : Polynomial ℚ) ^ (4 * (i + 1))) * X)
      hidx).symm
  have hqp_extract : ∀ {k : ℕ}, H < k →
      qPoch (X : Polynomial ℚ) (X ^ 2) k =
        (1 - X ^ n) * ∏ i ∈ (range k).erase H, (1 - X * (X ^ 2) ^ i) := by
    intro k hk
    unfold qPoch
    rw [← Finset.mul_prod_erase (range k) _ (mem_range.mpr hk)]
    congr 1
    have : (X : Polynomial ℚ) * (X ^ 2) ^ H = X ^ n := by
      calc (X : Polynomial ℚ) * (X ^ 2) ^ H = X ^ (2 * H + 1) := by ring
        _ = X ^ n := by rw [h2H1]
    rw [this]
  -- Apply `X_sub_C_sq_dvd_of_eval_and_deriv`!
  refine X_sub_C_sq_dvd_of_eval_and_deriv ?_ ?_
  · -- Part 1: `(derivQAt ζ (N_L n)).eval xj = 0` — every `k ∈ range n` has 2 vanishing factors!
    unfold N_L
    rw [derivQAt_sum, eval_finsetSum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < n := mem_range.mp hk
    by_cases hkj : k < j
    · -- `k < j`: `tailD n k` has `j - 1` and `n - j - 1`!
      have h_nj : n - j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
      have h_j : j - 1 ∈ (Finset.Ico k (n - 1)).erase (n - j - 1) :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr (by omega)⟩
      have hfac : termNL n k = linE (4 * j) * linE (4 * (n - j)) *
          (C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) * qPoch X (X ^ 2) k *
            tailQ n k * X ^ (3 * k * k)) * symPoch 1 2 k *
            ∏ i ∈ ((Finset.Ico k (n - 1)).erase (n - j - 1)).erase (j - 1), linE (4 * (i + 1))) := by
        unfold termNL
        rw [htailD_extract h_nj, ← Finset.mul_prod_erase _ _ h_j,
          show n - j - 1 + 1 = n - j by omega, show j - 1 + 1 = j by omega]
        ring
      rw [hfac]
      exact derivQAt_mul2_eval_zero ζ xj _ _ _ hlin_0_j hlin_0_nj
    · by_cases hknj : k < n - j
      · -- `j ≤ k < n - j`: `symPoch 1 2 k` has `t0` and `tailD n k` has `n - j - 1`!
        have ht0_m : t0 ∈ range k := mem_range.mpr (by omega)
        have h_nj : n - j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
        have hfac : termNL n k = linE (1 + 2 * t0) * linE (4 * (n - j)) *
            (C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) * qPoch X (X ^ 2) k *
              tailQ n k * X ^ (3 * k * k)) *
              (∏ i ∈ (range k).erase t0, linE (1 + 2 * i)) *
              ∏ i ∈ (Finset.Ico k (n - 1)).erase (n - j - 1), linE (4 * (i + 1))) := by
          unfold termNL
          rw [hsym_extract ht0_m, htailD_extract h_nj, show n - j - 1 + 1 = n - j by omega]
          ring
        rw [hfac]
        exact derivQAt_mul2_eval_zero ζ xj _ _ _ hlin_0_t0 hlin_0_nj
      · -- `n - j ≤ k < n`: `qPoch X (X^2) k` has `1 - X^n` and `symPoch 1 2 k` has `t0`!
        have ht0_m : t0 ∈ range k := mem_range.mpr (by omega)
        have hfac : termNL n k = C (1 - (X : Polynomial ℚ) ^ n) * linE (1 + 2 * t0) *
            (C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) *
              (∏ i ∈ (range k).erase H, (1 - X * (X ^ 2) ^ i)) *
              tailQ n k * X ^ (3 * k * k)) *
              (∏ i ∈ (range k).erase t0, linE (1 + 2 * i)) * tailD n k) := by
          unfold termNL
          rw [hqp_extract (by omega), hsym_extract ht0_m]
          simp only [C_mul]; ring
        rw [hfac]
        exact derivQAt_mul2_eval_zero ζ xj _ _ _ h1Xn_0 hlin_0_t0
  · -- Part 2: `(derivQAt ζ (N_L n)).derivative.eval xj = 0`!
    -- Define the reduced polynomial `restH k` for `k ≤ H` (omitting the two vanishing factors
    -- `(4*j)` or `(1+2*t0)` and `4*(n-j)`), and `U_H k = (evalAtQ ζ (restH k)).eval xj`.
    set restH : ℕ → Polynomial (Polynomial ℚ) := fun k =>
      if k < j then
        C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) * qPoch X (X ^ 2) k *
          tailQ n k * X ^ (3 * k * k)) * symPoch 1 2 k *
          ∏ i ∈ ((Finset.Ico k (n - 1)).erase (n - j - 1)).erase (j - 1), linE (4 * (i + 1))
      else
        C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) * qPoch X (X ^ 2) k *
          tailQ n k * X ^ (3 * k * k)) *
          (∏ i ∈ (range k).erase t0, linE (1 + 2 * i)) *
          ∏ i ∈ (Finset.Ico k (n - 1)).erase (n - j - 1), linE (4 * (i + 1))
    -- From `evalAtQ ζ (N_L n) = 0`, deduce `∑ k ∈ range (H + 1), (evalAtQ ζ (restH k)).eval xj = 0`!
    have hsum_UH : ∑ k ∈ range (H + 1), (evalAtQ ζ (restH k)).eval xj = 0 := by
      have hlin_eq : evalAtQ ζ (linE (1 + 2 * t0)) = evalAtQ ζ (linE (4 * j)) := by
        rw [evalAtQ_linE, evalAtQ_linE, hpow_t0]
        have h2 : ζ ^ (2 * (1 + 2 * t0)) = ζ ^ (2 * (4 * j)) := by
          rw [mul_comm 2 (1 + 2 * t0), pow_mul, hpow_t0, ← pow_mul, mul_comm]
        rw [h2]
      have hfac_NL : evalAtQ ζ (N_L n) =
          evalAtQ ζ (linE (4 * j)) * evalAtQ ζ (linE (4 * (n - j))) *
            ∑ k ∈ range (H + 1), evalAtQ ζ (restH k) := by
        unfold N_L
        rw [evalAtQ_sum, ← Finset.sum_subset (Finset.range_mono (by omega : H + 1 ≤ n))]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_le : k ≤ H := Nat.lt_succ_iff.mp (mem_range.mp hk)
          by_cases hkj : k < j
          · have h_nj : n - j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
            have h_j : j - 1 ∈ (Finset.Ico k (n - 1)).erase (n - j - 1) :=
              Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr (by omega)⟩
            have hterm : termNL n k = linE (4 * j) * linE (4 * (n - j)) * restH k := by
              unfold termNL; simp only [restH, if_pos hkj]
              rw [htailD_extract h_nj, ← Finset.mul_prod_erase _ _ h_j,
                show n - j - 1 + 1 = n - j by omega, show j - 1 + 1 = j by omega]
              ring
            rw [hterm, evalAtQ_mul, evalAtQ_mul]
          · have ht0_m : t0 ∈ range k := mem_range.mpr (by omega)
            have h_nj : n - j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
            have hterm : termNL n k = linE (1 + 2 * t0) * linE (4 * (n - j)) * restH k := by
              unfold termNL; simp only [restH, if_neg hkj]
              rw [hsym_extract ht0_m, htailD_extract h_nj, show n - j - 1 + 1 = n - j by omega]
              ring
            rw [hterm, evalAtQ_mul, evalAtQ_mul, hlin_eq]
        · intro k hk hnk
          have hk_gt : H < k := by rw [mem_range] at hk hnk; omega
          unfold termNL
          rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C]
          have h0 : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 2) k) = 0 := by
            have : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 2) k) = qPoch ζ (ζ ^ 2) k := by
              unfold qPoch; simp
            rw [this]
            refine qPoch_eq_zero_of_exists ⟨H, hk_gt, ?_⟩
            calc ζ * (ζ ^ 2) ^ H = ζ ^ (2 * H + 1) := by ring
              _ = ζ ^ n := by rw [h2H1]
              _ = 1 := hζn
          simp [h0]
      rw [hNL0] at hfac_NL
      have hne_lin : evalAtQ ζ (linE (4 * j)) * evalAtQ ζ (linE (4 * (n - j))) ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · intro hz
          have h1 := congr_arg (fun p => p.coeff 1) hz
          rw [evalAtQ_linE] at h1
          simp only [coeff_sub, coeff_C, coeff_C_mul_X, one_ne_zero, ↓reduceIte, zero_sub,
            neg_eq_zero, coeff_zero] at h1
          exact pow_ne_zero (4 * j) hζ_ne h1
        · intro hz
          have h1 := congr_arg (fun p => p.coeff 1) hz
          rw [evalAtQ_linE] at h1
          simp only [coeff_sub, coeff_C, coeff_C_mul_X, one_ne_zero, ↓reduceIte, zero_sub,
            neg_eq_zero, coeff_zero] at h1
          exact pow_ne_zero (4 * (n - j)) hζ_ne h1
      have hsum_poly : ∑ k ∈ range (H + 1), evalAtQ ζ (restH k) = 0 :=
        (mul_eq_zero.mp hfac_NL.symm).resolve_left hne_lin
      have hev := congr_arg (Polynomial.eval xj) hsum_poly
      simpa only [eval_finsetSum, eval_zero] using hev
    -- Define Block 1 (`U1 s = (evalAtQ ζ (restH (j + s))).eval xj`) and Block 2 (`U2 s`)!
    set U1 : ℕ → ℂ := fun s => (evalAtQ ζ (restH (j + s))).eval xj
    set restB2 : ℕ → Polynomial (Polynomial ℚ) := fun s =>
      let k := n - j + s
      C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) *
        (∏ i ∈ (range k).erase H, (1 - X * (X ^ 2) ^ i)) *
        tailQ n k * X ^ (3 * k * k)) *
        (∏ i ∈ (range k).erase t0, linE (1 + 2 * i)) * tailD n k
    set U2 : ℕ → ℂ := fun s => (evalAtQ ζ (restB2 s)).eval xj
    -- Compute `(derivQAt ζ (N_L n)).derivative.eval xj` by splitting `range n` into the 5 ranges!
    have hderiv_split : (derivQAt ζ (N_L n)).derivative.eval xj =
        (n : ℂ) * ζ⁻¹ * (u - u⁻¹) * (∑ s ∈ range (M + 1), U1 s) +
        (n : ℂ) * ζ⁻¹ * u * (∑ s ∈ range (M + 1), U2 s) := by
      unfold N_L
      rw [derivQAt_sum, derivative_sum, eval_finsetSum]
      set g : ℕ → ℂ := fun k => (derivQAt ζ (termNL n k)).derivative.eval xj
      change ∑ k ∈ range n, g k = _
      -- Split `range n = Ico 0 (H + 1) + Ico (H + 1) (n - j) + Ico (n - j) (t1 + 1) + Ico (t1 + 1) n`
      have hs1 : ∑ k ∈ range n, g k =
          (∑ k ∈ range (H + 1), g k) +
          (∑ k ∈ Finset.Ico (H + 1) (n - j), g k) +
          (∑ k ∈ Finset.Ico (n - j) (t1 + 1), g k) +
          (∑ k ∈ Finset.Ico (t1 + 1) n, g k) := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive g (by omega : 0 ≤ H + 1) (by omega : H + 1 ≤ n - j),
          Finset.sum_Ico_consecutive g (by omega : 0 ≤ n - j) (by omega : n - j ≤ t1 + 1),
          Finset.sum_Ico_consecutive g (by omega : 0 ≤ t1 + 1) (by omega : t1 + 1 ≤ n)]
      -- Range 3 (`H + 1 ≤ k < n - j`): 3 vanishing factors (`1 - X^n`, `linE (1+2*t0)`, `linE (4*(n-j))`) → 0!
      have hR3 : ∑ k ∈ Finset.Ico (H + 1) (n - j), g k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        dsimp only [g]
        have hfac : termNL n k =
            C (1 - (X : Polynomial ℚ) ^ n) * linE (1 + 2 * t0) * linE (4 * (n - j)) *
            (C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) *
              (∏ i ∈ (range k).erase H, (1 - X * (X ^ 2) ^ i)) *
              tailQ n k * X ^ (3 * k * k)) *
              (∏ i ∈ (range k).erase t0, linE (1 + 2 * i)) *
              ∏ i ∈ (Finset.Ico k (n - 1)).erase (n - j - 1), linE (4 * (i + 1))) := by
          unfold termNL
          rw [hqp_extract (by omega), hsym_extract (idx := t0) (mem_range.mpr (by omega)),
            htailD_extract (idx := n - j - 1) (Finset.mem_Ico.mpr (by omega)),
            show n - j - 1 + 1 = n - j by omega]
          simp only [C_mul]; ring
        rw [hfac]
        exact derivQAt_deriv_mul3_eval_zero ζ xj _ _ _ _ h1Xn_0 hlin_0_t0 hlin_0_nj
      -- Range 5 (`t1 + 1 ≤ k < n`): 3 vanishing factors (`1 - X^n`, `linE (1+2*t0)`, `linE (1+2*t1)`) → 0!
      have hR5 : ∑ k ∈ Finset.Ico (t1 + 1) n, g k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        dsimp only [g]
        have ht0_m : t0 ∈ range k := mem_range.mpr (by omega)
        have ht1_m : t1 ∈ (range k).erase t0 := Finset.mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
        have hfac : termNL n k =
            C (1 - (X : Polynomial ℚ) ^ n) * linE (1 + 2 * t0) * linE (1 + 2 * t1) *
            (C ((-1 : Polynomial ℚ) ^ k * qInt X (6 * k + 1) *
              (∏ i ∈ (range k).erase H, (1 - X * (X ^ 2) ^ i)) *
              tailQ n k * X ^ (3 * k * k)) *
              (∏ i ∈ ((range k).erase t0).erase t1, linE (1 + 2 * i)) * tailD n k) := by
          unfold termNL
          rw [hqp_extract (by omega), hsym_extract ht0_m, ← Finset.mul_prod_erase _ _ ht1_m]
          simp only [C_mul]; ring
        rw [hfac]
        exact derivQAt_deriv_mul3_eval_zero ζ xj _ _ _ _ h1Xn_0 hlin_0_t0 hlin_0_t1
      -- Ranges 1 & 2 (`0 ≤ k ≤ H`):
      have hR12 : ∑ k ∈ range (H + 1), g k =
          (n : ℂ) * ζ⁻¹ * (u - u⁻¹) * (∑ s ∈ range (M + 1), U1 s) := by
        have hterm12 : ∀ k ∈ range (H + 1),
            g k = ((4 * (n : ℂ) - 8 * (j : ℂ)) * ζ⁻¹ * (u - u⁻¹)) * (evalAtQ ζ (restH k)).eval xj +
              if k < j then 0 else ((n : ℂ) * ζ⁻¹ * (u - u⁻¹)) * (evalAtQ ζ (restH k)).eval xj := by
          intro k hk
          have hk_le : k ≤ H := Nat.lt_succ_iff.mp (mem_range.mp hk)
          dsimp only [g]
          by_cases hkj : k < j
          · rw [if_pos hkj, add_zero]
            have h_nj : n - j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
            have h_j : j - 1 ∈ (Finset.Ico k (n - 1)).erase (n - j - 1) :=
              Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr (by omega)⟩
            have hfac : termNL n k = linE (4 * j) * linE (4 * (n - j)) * restH k := by
              unfold termNL; simp only [restH, if_pos hkj]
              rw [htailD_extract h_nj, ← Finset.mul_prod_erase _ _ h_j,
                show n - j - 1 + 1 = n - j by omega, show j - 1 + 1 = j by omega]
              ring
            rw [hfac, derivQAt_deriv_mul2_eval ζ xj _ _ _ hlin_0_j hlin_0_nj,
              linE_mixed_coeff hζ_ne hu_ne rfl hpow_nj]
            congr 1; push_cast [show j ≤ n by omega]; ring
          · rw [if_neg hkj]
            have ht0_m : t0 ∈ range k := mem_range.mpr (by omega)
            have h_nj : n - j - 1 ∈ Finset.Ico k (n - 1) := Finset.mem_Ico.mpr (by omega)
            have hfac : termNL n k = linE (1 + 2 * t0) * linE (4 * (n - j)) * restH k := by
              unfold termNL; simp only [restH, if_neg hkj]
              rw [hsym_extract ht0_m, htailD_extract h_nj, show n - j - 1 + 1 = n - j by omega]
              ring
            rw [hfac, derivQAt_deriv_mul2_eval ζ xj _ _ _ hlin_0_t0 hlin_0_nj,
              linE_mixed_coeff hζ_ne hu_ne hpow_t0 hpow_nj, ht0_eq]
            have h4jn : ((4 * j - n : ℕ) : ℂ) = 4 * (j : ℂ) - n := by
              rw [Nat.cast_sub (by omega)]; push_cast; rfl
            have hnj : ((n - j : ℕ) : ℂ) = (n : ℂ) - j := Nat.cast_sub (by omega)
            rw [h4jn, Nat.cast_mul, hnj]; push_cast; ring
        rw [Finset.sum_congr rfl hterm12, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_UH,
          mul_zero, zero_add]
        rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) (by omega : j ≤ H + 1)]
        have hzero_lt : ∑ k ∈ Finset.Ico 0 j,
            (if k < j then (0 : ℂ) else (n : ℂ) * ζ⁻¹ * (u - u⁻¹) * (evalAtQ ζ (restH k)).eval xj) = 0 :=
          Finset.sum_eq_zero fun k hk => if_pos (Finset.mem_Ico.mp hk).2
        rw [hzero_lt, zero_add, Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro s hs; rw [mem_range] at hs; exact ⟨j + s, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          rw [if_neg (by omega)]
          dsimp only [U1]
          rw [show j + (k - j) = k by omega]
      -- Range 4 (`n - j ≤ k ≤ t1 = n - j + M`, Block 2):
      have hR4 : ∑ k ∈ Finset.Ico (n - j) (t1 + 1), g k =
          (n : ℂ) * ζ⁻¹ * u * (∑ s ∈ range (M + 1), U2 s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - (n - j)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro s hs; rw [mem_range] at hs; exact ⟨n - j + s, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          set s := k - (n - j)
          have hks : n - j + s = k := by omega
          dsimp only [g, U2]
          have hfac : termNL n k = C (1 - (X : Polynomial ℚ) ^ n) * linE (1 + 2 * t0) * restB2 s := by
            unfold termNL; dsimp only [restB2]; rw [hks]
            rw [hqp_extract (by omega), hsym_extract (idx := t0) (mem_range.mpr (by omega))]
            simp only [C_mul]; ring
          rw [hfac, derivQAt_deriv_mul2_eval ζ xj _ _ _ h1Xn_0 hlin_0_t0]
          have h1Xn_d : (derivQAt ζ (C (1 - (X : Polynomial ℚ) ^ n))).eval xj = -(n : ℂ) * ζ⁻¹ := by
            rw [derivQAt_C, eval_C]
            simp only [derivative_sub, derivative_one, derivative_X_pow, zero_sub, map_neg, map_mul,
              map_natCast, map_pow, aeval_X]
            apply mul_right_cancel₀ hζ_ne
            rw [mul_assoc, inv_mul_cancel₀ hζ_ne, mul_one, ← neg_mul, mul_assoc, ← pow_succ,
              Nat.sub_add_cancel hn0, hζn, mul_one]
          have h1Xn_x : (evalAtQ ζ (C (1 - (X : Polynomial ℚ) ^ n))).derivative.eval xj = 0 := by
            rw [evalAtQ_C, derivative_C, eval_zero]
          rw [h1Xn_d, h1Xn_x, deriv_evalAtQ_linE, hpow_t0]
          ring
      rw [hs1, hR12, hR3, hR4, hR5, add_zero, add_zero]
    rw [hderiv_split]
    -- Now evaluate `∑ U1 s = U1 0 * quadSum A1 ζ M` and `∑ U2 s = U2 0 * quadSum A2 ζ M`!
    set A1 : ℂ := ζ ^ (6 * j + 1)
    set A2 : ℂ := ζ ^ (-(6 * (j : ℤ)) + 1)
    have hA1_eq : A1 = ζ ^ (-(2 + 6 * (M : ℤ))) := by
      dsimp only [A1]
      apply mul_right_cancel₀ (zpow_ne_zero (2 + 6 * (M : ℤ)) hζ_ne)
      rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hζ_ne), ← zpow_natCast, ← zpow_add₀ hζ_ne]
      have hexp : ((6 * j + 1 : ℕ) : ℤ) + (2 + 6 * (M : ℤ)) = ((3 * n : ℕ) : ℤ) := by
        push_cast; omega
      rw [hexp, zpow_natCast, mul_comm 3 n, pow_mul, hζn, one_pow]
    have hA2_eq : A2 = ζ ^ ((4 + 6 * M : ℕ) : ℤ) := by
      dsimp only [A2]
      apply mul_right_cancel₀ (zpow_ne_zero (6 * (j : ℤ)) hζ_ne)
      rw [← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne]
      have h1 : -(6 * (j : ℤ)) + 1 + 6 * (j : ℤ) = 1 := by ring
      have h2 : ((4 + 6 * M : ℕ) : ℤ) + 6 * (j : ℤ) = ((3 * n + 1 : ℕ) : ℤ) := by
        push_cast; omega
      rw [h1, h2, zpow_one, zpow_natCast, pow_succ, mul_comm 3 n, pow_mul, hζn, one_pow, one_mul]
    -- Nonzero helper for even exponents `< 2*n`!
    have heven_ne : ∀ k : ℤ, k ≠ 0 → Even k → |k| ≤ 8 * (M : ℤ) + 8 → 1 - ζ ^ k ≠ 0 := by
      intro k hk0 hke hkb
      have hb := abs_le.mp hkb
      exact one_sub_zpow_ne_zero_of_even hn_odd hprim hk0 hke (by omega) (by omega)
    -- Nonzero check for `1 - ζ^(4*i)` for `0 < i < n` (since `gcd(4, n) = 1`)!
    have h4_ne : ∀ i : ℕ, 0 < i → i < n → 1 - ζ ^ (4 * i) ≠ 0 := by
      intro i hi1 hi2 hz
      have h1 : ζ ^ (4 * i) = 1 := (sub_eq_zero.mp hz).symm
      have hcop4 : Nat.Coprime 4 n := by
        have : Nat.Coprime 2 n := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hn_odd)
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using this.pow_left 2
      have hdvd : n ∣ i := hcop4.symm.dvd_of_dvd_mul_left (hprim.dvd_of_pow_eq_one _ h1)
      have hle : n ≤ i := Nat.le_of_dvd hi1 hdvd
      omega
    -- Express `U1 s = U1 0 * termS A1 ζ M s` for all `s ≤ M`!
    have hU1_term : ∀ s ∈ range (M + 1), U1 s = U1 0 * termS A1 ζ M s := by
      intro s hs
      have hs_le : s ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hs)
      -- Explicit formula for `U1 s` (`k = j + s`, note `¬ (j + s < j)`):
      have hU1_val : ∀ s' ≤ M,
          U1 s' = (-1 : ℂ) ^ (j + s') * qInt ζ (6 * (j + s') + 1) * qPoch ζ (ζ ^ 2) (j + s') *
            qPoch (ζ ^ (4 * (j + s' + 1))) (ζ ^ 4) (n - 1 - (j + s')) * ζ ^ (3 * (j + s') * (j + s')) *
            (∏ i ∈ (range (j + s')).erase t0, (1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) *
            (∏ i ∈ (Finset.Ico (j + s') (n - 1)).erase (n - j - 1),
              (1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) := by
        intro s' _
        dsimp only [U1, restH]
        rw [if_neg (by omega)]
        rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C, evalAtQ_prod, evalAtQ_prod,
          eval_mul, eval_mul, eval_C, eval_prod, eval_prod]
        congr 1
        · congr 1
          · simp only [map_mul, map_pow, map_neg, map_one, aeval_X]
            have hqi : aeval ζ (qInt (X : Polynomial ℚ) (6 * (j + s') + 1)) = qInt ζ (6 * (j + s') + 1) := by
              unfold qInt; simp
            have hqp1 : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 2) (j + s')) = qPoch ζ (ζ ^ 2) (j + s') := by
              unfold qPoch; simp
            have htail : aeval ζ (tailQ n (j + s')) =
                qPoch (ζ ^ (4 * (j + s' + 1))) (ζ ^ 4) (n - 1 - (j + s')) := by
              unfold tailQ qPoch; simp
            rw [hqi, hqp1, htail]
          · refine Finset.prod_congr rfl fun i _ => eval_linE_add_inv hu_ne (1 + 2 * i)
        · refine Finset.prod_congr rfl fun i _ => eval_linE_add_inv hu_ne (4 * (i + 1))
      rw [hU1_val s hs_le, hU1_val 0 (Nat.zero_le M), add_zero]
      -- Split each factor at `j + s` vs `j`!
      have hqp_split : qPoch ζ (ζ ^ 2) (j + s) = qPoch ζ (ζ ^ 2) j * qPoch (ζ ^ (-((2 * M : ℕ) : ℤ))) (ζ ^ 2) s := by
        rw [qPoch_add]
        congr 2
        apply mul_right_cancel₀ (pow_ne_zero (2 * M) hζ_ne)
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hζ_ne)]
        calc ζ * (ζ ^ 2) ^ j * ζ ^ (2 * M) = ζ ^ (2 * M + 2 * j + 1) := by ring
          _ = ζ ^ n := by rw [show 2 * M + 2 * j + 1 = n by omega]
          _ = 1 := hζn
      have hsym_split :
          ∏ i ∈ (range (j + s)).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) =
          (∏ i ∈ (range j).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i)))) *
          (qPoch A1 (ζ ^ 2) s * qPoch (ζ ^ (2 + 2 * M)) (ζ ^ 2) s) := by
        have hdisj : Disjoint ((range j).erase t0) (Finset.Ico j (j + s)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have := (Finset.mem_erase.mp hx1).2; rw [mem_range] at this
          rw [Finset.mem_Ico] at hx2; omega
        have hunion : (range (j + s)).erase t0 = (range j).erase t0 ∪ Finset.Ico j (j + s) := by
          ext x; simp only [Finset.mem_erase, mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        rw [Finset.prod_mul_distrib]
        congr 1
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            dsimp only [u, A1]
            have : 4 * j + (1 + 2 * i) = (6 * j + 1) + 2 * (i - j) := by omega
            calc ζ ^ (4 * j) * ζ ^ (1 + 2 * i) = ζ ^ (4 * j + (1 + 2 * i)) := by rw [← pow_add]
              _ = ζ ^ ((6 * j + 1) + 2 * (i - j)) := by rw [this]
              _ = ζ ^ (6 * j + 1) * (ζ ^ 2) ^ (i - j) := by ring
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            apply mul_left_cancel₀ hu_ne
            rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
            dsimp only [u]
            have : 4 * j + (2 + 2 * M) + 2 * (i - j) = (1 + 2 * i) + n := by omega
            calc ζ ^ (1 + 2 * i) = ζ ^ (1 + 2 * i) * ζ ^ n := by rw [hζn, mul_one]
              _ = ζ ^ ((1 + 2 * i) + n) := by rw [← pow_add]
              _ = ζ ^ (4 * j + (2 + 2 * M) + 2 * (i - j)) := by rw [← this]
              _ = ζ ^ (4 * j) * (ζ ^ (2 + 2 * M) * (ζ ^ 2) ^ (i - j)) := by ring
      have htailQ_split :
          qPoch (ζ ^ (4 * (j + 1))) (ζ ^ 4) (n - 1 - j) =
          qPoch (A1 * ζ ^ (4 + 2 * M)) (ζ ^ 4) s *
          qPoch (ζ ^ (4 * (j + s + 1))) (ζ ^ 4) (n - 1 - (j + s)) := by
        have h1 : n - 1 - j = s + (n - 1 - (j + s)) := by omega
        rw [h1, qPoch_add]
        congr 1
        · congr 1
          dsimp only [A1]
          have : (6 * j + 1) + (4 + 2 * M) = n + 4 * (j + 1) := by omega
          calc ζ ^ (4 * (j + 1)) = ζ ^ n * ζ ^ (4 * (j + 1)) := by rw [hζn, one_mul]
            _ = ζ ^ (n + 4 * (j + 1)) := by rw [← pow_add]
            _ = ζ ^ ((6 * j + 1) + (4 + 2 * M)) := by rw [← this]
            _ = ζ ^ (6 * j + 1) * ζ ^ (4 + 2 * M) := by rw [pow_add]
        · congr 1
          have : 4 * (j + 1) + 4 * s = 4 * (j + s + 1) := by ring
          calc ζ ^ (4 * (j + 1)) * (ζ ^ 4) ^ s = ζ ^ (4 * (j + 1) + 4 * s) := by ring
            _ = ζ ^ (4 * (j + s + 1)) := by rw [this]
      have htailD_split :
          ∏ i ∈ (Finset.Ico j (n - 1)).erase (n - j - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) =
          (qPoch (A1 * ζ ^ (2 - ((2 * M : ℕ) : ℤ))) (ζ ^ 4) s * qPoch (ζ ^ 4) (ζ ^ 4) s) *
          ∏ i ∈ (Finset.Ico (j + s) (n - 1)).erase (n - j - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) := by
        have hdisj : Disjoint (Finset.Ico j (j + s)) ((Finset.Ico (j + s) (n - 1)).erase (n - j - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_Ico] at hx1
          have := (Finset.mem_erase.mp hx2).2; rw [Finset.mem_Ico] at this; omega
        have hunion : (Finset.Ico j (n - 1)).erase (n - j - 1) =
            Finset.Ico j (j + s) ∪ (Finset.Ico (j + s) (n - 1)).erase (n - j - 1) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_union]; omega
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        rw [Finset.prod_mul_distrib]
        congr 1
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            rw [hA1_eq, ← zpow_add₀ hζ_ne]
            have hexp : -(2 + 6 * (M : ℤ)) + (2 - ((2 * M : ℕ) : ℤ)) = -(8 * (M : ℤ)) := by push_cast; ring
            rw [hexp]
            apply mul_right_cancel₀ (zpow_ne_zero (8 * (M : ℤ)) hζ_ne)
            rw [mul_right_comm (ζ ^ (-(8 * (M : ℤ)))), zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hζ_ne),
              one_mul, show (8 * (M : ℤ)) = ((8 * M : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
            dsimp only [u]
            have h1 : 4 * j + 4 * (i + 1) + 8 * M = 4 * n + 4 * (i - j) := by omega
            calc ζ ^ (4 * j) * ζ ^ (4 * (i + 1)) * ζ ^ (8 * M)
                = ζ ^ (4 * j + 4 * (i + 1) + 8 * M) := by rw [← pow_add, ← pow_add]
              _ = ζ ^ (4 * n + 4 * (i - j)) := by rw [h1]
              _ = (ζ ^ n) ^ 4 * (ζ ^ 4) ^ (i - j) := by ring
              _ = (ζ ^ 4) ^ (i - j) := by rw [hζn, one_pow, one_mul]
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            apply mul_left_cancel₀ hu_ne
            rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
            dsimp only [u]
            have : 4 * (i + 1) = 4 * j + 4 + 4 * (i - j) := by omega
            calc ζ ^ (4 * (i + 1)) = ζ ^ (4 * j + 4 + 4 * (i - j)) := by rw [this]
              _ = ζ ^ (4 * j) * (ζ ^ 4 * (ζ ^ 4) ^ (i - j)) := by ring
      -- Nonzero checks for the 4 denominators of `termS A1 ζ M s`:
      have h1A1_ne : 1 - A1 ≠ 0 := by
        rw [hA1_eq]
        exact heven_ne _ (by omega) ⟨-(1 + 3 * M), by ring⟩ (abs_le.mpr ⟨by omega, by omega⟩)
      have hD1_ne : qPoch (ζ ^ 4) (ζ ^ 4) s ≠ 0 := by
        unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [show ζ ^ 4 * (ζ ^ 4) ^ i = ζ ^ (4 * (i + 1)) by ring]
        exact h4_ne (i + 1) (by omega) (by omega)
      have hD2_ne : qPoch (A1 * ζ ^ (2 - ((2 * M : ℕ) : ℤ))) (ζ ^ 4) s ≠ 0 := by
        unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA1_eq, ← zpow_add₀ hζ_ne, ← pow_mul, ← zpow_natCast ζ (4 * i),
          ← zpow_add₀ hζ_ne]
        exact heven_ne _ (by push_cast; omega) ⟨-4 * M + 2 * i, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
      have hD3_ne : qPoch (A1 * ζ ^ (4 + 2 * M)) (ζ ^ 4) s ≠ 0 := by
        unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA1_eq, ← zpow_natCast ζ (4 + 2 * M), ← zpow_add₀ hζ_ne, ← pow_mul,
          ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
        exact heven_ne _ (by push_cast; omega) ⟨1 - 2 * M + 2 * i, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
      have hqi_rel : qInt ζ (6 * (j + s) + 1) * (1 - A1) =
          qInt ζ (6 * j + 1) * (1 - A1 * ζ ^ (6 * s)) := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hζ1.symm)
        rw [mul_right_comm (qInt ζ (6 * (j + s) + 1)), qInt_mul_one_sub,
          mul_right_comm (qInt ζ (6 * j + 1)), qInt_mul_one_sub]
        dsimp only [A1]; ring
      have hpow_rel : ζ ^ (3 * (j + s) * (j + s)) = ζ ^ (3 * j * j) * ζ ^ (3 * s * s) * (A1 / ζ) ^ s := by
        have h1 : A1 / ζ = ζ ^ (6 * j) := by
          dsimp only [A1]; rw [pow_succ, mul_div_cancel_right₀ _ hζ_ne]
        rw [h1, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; ring
      unfold termS
      rw [hqp_split, hsym_split, htailQ_split, htailD_split, hpow_rel, pow_add (-1 : ℂ) j s]
      have hqi_div : qInt ζ (6 * (j + s) + 1) = qInt ζ (6 * j + 1) * ((1 - A1 * ζ ^ (6 * s)) / (1 - A1)) := by
        rw [← mul_div_assoc, eq_div_iff h1A1_ne]; exact hqi_rel
      rw [hqi_div]
      generalize qPoch ζ (ζ ^ 2) j = g_qp
      generalize qPoch (ζ ^ (4 * (j + s + 1))) (ζ ^ 4) (n - 1 - (j + s)) = g_tq
      generalize ∏ i ∈ (range j).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) = g_sp
      generalize ∏ i ∈ (Finset.Ico (j + s) (n - 1)).erase (n - j - 1),
        ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) = g_td
      generalize qPoch A1 (ζ ^ 2) s = g_s1
      generalize qPoch (ζ ^ (2 + 2 * M)) (ζ ^ 2) s = g_s2
      generalize qPoch (ζ ^ (-((2 * M : ℕ) : ℤ))) (ζ ^ 2) s = g_s3
      generalize qPoch (ζ ^ 4) (ζ ^ 4) s = g_d1 at hD1_ne ⊢
      generalize qPoch (A1 * ζ ^ (2 - ((2 * M : ℕ) : ℤ))) (ζ ^ 4) s = g_d2 at hD2_ne ⊢
      generalize qPoch (A1 * ζ ^ (4 + 2 * M)) (ζ ^ 4) s = g_d3 at hD3_ne ⊢
      generalize 1 - A1 = g_a at h1A1_ne ⊢
      generalize 1 - A1 * ζ ^ (6 * s) = g_a6
      generalize qInt ζ (6 * j + 1) = g_qi
      generalize (-1 : ℂ) ^ j = g_mj
      generalize (-1 : ℂ) ^ s = g_ms
      generalize ζ ^ (3 * j * j) = g_zj
      generalize ζ ^ (3 * s * s) = g_zs
      generalize (A1 / ζ) ^ s = g_as
      have hden_d : g_d1 * g_d2 * g_d3 ≠ 0 := mul_ne_zero (mul_ne_zero hD1_ne hD2_ne) hD3_ne
      apply mul_right_cancel₀ (mul_ne_zero h1A1_ne hden_d)
      simp only [div_eq_mul_inv]
      calc g_mj * g_ms * (g_qi * (g_a6 * g_a⁻¹)) * (g_qp * g_s3) * g_tq * (g_zj * g_zs * g_as) *
              (g_sp * (g_s1 * g_s2)) * g_td * (g_a * (g_d1 * g_d2 * g_d3))
          = (g_mj * g_ms * g_qi * g_a6 * g_qp * g_s3 * g_tq * g_zj * g_zs * g_as *
              g_sp * g_s1 * g_s2 * g_td * (g_d1 * g_d2 * g_d3)) * (g_a⁻¹ * g_a) := by ring
        _ = g_mj * g_ms * g_qi * g_a6 * g_qp * g_s3 * g_tq * g_zj * g_zs * g_as *
              g_sp * g_s1 * g_s2 * g_td * (g_d1 * g_d2 * g_d3) := by
            rw [inv_mul_cancel₀ h1A1_ne, mul_one]
        _ = (g_mj * g_ms * g_qi * g_a6 * g_qp * g_s3 * g_tq * g_zj * g_zs * g_as *
              g_sp * g_s1 * g_s2 * g_td * (g_d1 * g_d2 * g_d3)) *
              (g_a⁻¹ * g_a) * ((g_d1 * g_d2 * g_d3)⁻¹ * (g_d1 * g_d2 * g_d3)) := by
            rw [inv_mul_cancel₀ h1A1_ne, inv_mul_cancel₀ hden_d, mul_one, mul_one]
        _ = g_mj * g_qi * g_qp * (g_d3 * g_tq) * g_zj * g_sp * (g_d2 * g_d1 * g_td) *
              (g_ms * g_a6 * g_a⁻¹ * (g_s1 * g_s2 * g_s3) * (g_d1 * g_d2 * g_d3)⁻¹ * g_zs * g_as) *
              (g_a * (g_d1 * g_d2 * g_d3)) := by ring
    -- Express `U2 s = U2 0 * termS A2 ζ M s` for all `s ≤ M`!
    have hU2_term : ∀ s ∈ range (M + 1), U2 s = U2 0 * termS A2 ζ M s := by
      intro s hs
      have hs_le : s ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hs)
      have hU2_val : ∀ s' ≤ M,
          U2 s' = (-1 : ℂ) ^ (n - j + s') * qInt ζ (6 * (n - j + s') + 1) *
            (∏ i ∈ (range (n - j + s')).erase H, (1 - ζ ^ (1 + 2 * i))) *
            qPoch (ζ ^ (4 * (n - j + s' + 1))) (ζ ^ 4) (n - 1 - (n - j + s')) *
            ζ ^ (3 * (n - j + s') * (n - j + s')) *
            (∏ i ∈ (range (n - j + s')).erase t0, (1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) *
            (∏ i ∈ Finset.Ico (n - j + s') (n - 1),
              (1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) := by
        intro s' _
        dsimp only [U2, restB2]
        rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C, evalAtQ_prod, evalAtQ_tailD,
          eval_mul, eval_mul, eval_C, eval_prod, eval_prod]
        congr 1
        · congr 1
          · simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, aeval_X]
            have hqi : aeval ζ (qInt (X : Polynomial ℚ) (6 * (n - j + s') + 1)) =
                qInt ζ (6 * (n - j + s') + 1) := by unfold qInt; simp
            have hqp1 : ∏ i ∈ (range (n - j + s')).erase H, (1 - ζ * (ζ ^ 2) ^ i) =
                ∏ i ∈ (range (n - j + s')).erase H, (1 - ζ ^ (1 + 2 * i)) :=
              Finset.prod_congr rfl fun i _ => by congr 1; ring
            have htail : aeval ζ (tailQ n (n - j + s')) =
                qPoch (ζ ^ (4 * (n - j + s' + 1))) (ζ ^ 4) (n - 1 - (n - j + s')) := by
              unfold tailQ qPoch; simp
            rw [hqi, hqp1, htail]
          · refine Finset.prod_congr rfl fun i _ => eval_linE_add_inv hu_ne (1 + 2 * i)
        · refine Finset.prod_congr rfl fun i _ => by
            have h8 : 8 * (i + 1) = 2 * (4 * (i + 1)) := by ring
            rw [h8]
            have := eval_linE_add_inv (ζ := ζ) hu_ne (4 * (i + 1))
            rwa [evalAtQ_linE] at this
      rw [hU2_val s hs_le, hU2_val 0 (Nat.zero_le M), add_zero]
      have hqp_split :
          ∏ i ∈ (range (n - j + s)).erase H, (1 - ζ ^ (1 + 2 * i)) =
          (∏ i ∈ (range (n - j)).erase H, (1 - ζ ^ (1 + 2 * i))) *
          qPoch (ζ ^ (2 + 2 * M)) (ζ ^ 2) s := by
        have hdisj : Disjoint ((range (n - j)).erase H) (Finset.Ico (n - j) (n - j + s)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have := (Finset.mem_erase.mp hx1).2; rw [mem_range] at this
          rw [Finset.mem_Ico] at hx2; omega
        have hunion : (range (n - j + s)).erase H =
            (range (n - j)).erase H ∪ Finset.Ico (n - j) (n - j + s) := by
          ext x; simp only [Finset.mem_erase, mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        unfold qPoch
        refine Finset.prod_bij (fun i _ => i - (n - j)) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro v hv; rw [mem_range] at hv; exact ⟨n - j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
          have : 1 + 2 * i = n + (2 + 2 * M) + 2 * (i - (n - j)) := by omega
          calc ζ ^ (1 + 2 * i) = ζ ^ (n + (2 + 2 * M) + 2 * (i - (n - j))) := by rw [this]
            _ = ζ ^ n * (ζ ^ (2 + 2 * M) * (ζ ^ 2) ^ (i - (n - j))) := by ring
            _ = ζ ^ (2 + 2 * M) * (ζ ^ 2) ^ (i - (n - j)) := by rw [hζn, one_mul]
      have hsym_split :
          ∏ i ∈ (range (n - j + s)).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) =
          (∏ i ∈ (range (n - j)).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i)))) *
          (qPoch (ζ ^ (-((2 * M : ℕ) : ℤ))) (ζ ^ 2) s * qPoch A2 (ζ ^ 2) s) := by
        have hdisj : Disjoint ((range (n - j)).erase t0) (Finset.Ico (n - j) (n - j + s)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have := (Finset.mem_erase.mp hx1).2; rw [mem_range] at this
          rw [Finset.mem_Ico] at hx2; omega
        have hunion : (range (n - j + s)).erase t0 =
            (range (n - j)).erase t0 ∪ Finset.Ico (n - j) (n - j + s) := by
          ext x; simp only [Finset.mem_erase, mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        rw [Finset.prod_mul_distrib]
        congr 1
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - (n - j)) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨n - j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            apply mul_right_cancel₀ (pow_ne_zero (2 * M) hζ_ne)
            rw [mul_right_comm (ζ ^ (-((2 * M : ℕ) : ℤ))), zpow_neg, zpow_natCast,
              inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_mul]
            dsimp only [u]
            have : 4 * j + (1 + 2 * i) + 2 * M = 3 * n + 2 * (i - (n - j)) := by omega
            calc ζ ^ (4 * j) * ζ ^ (1 + 2 * i) * ζ ^ (2 * M)
                = ζ ^ (4 * j + (1 + 2 * i) + 2 * M) := by rw [← pow_add, ← pow_add]
              _ = ζ ^ (3 * n + 2 * (i - (n - j))) := by rw [this]
              _ = (ζ ^ n) ^ 3 * (ζ ^ 2) ^ (i - (n - j)) := by ring
              _ = (ζ ^ 2) ^ (i - (n - j)) := by rw [hζn, one_pow, one_mul]
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - (n - j)) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨n - j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            rw [hA2_eq, zpow_natCast]
            apply mul_left_cancel₀ hu_ne
            rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
            dsimp only [u]
            have : 4 * j + (4 + 6 * M) + 2 * (i - (n - j)) = (1 + 2 * i) + n := by omega
            calc ζ ^ (1 + 2 * i) = ζ ^ (1 + 2 * i) * ζ ^ n := by rw [hζn, mul_one]
              _ = ζ ^ ((1 + 2 * i) + n) := by rw [← pow_add]
              _ = ζ ^ (4 * j + (4 + 6 * M) + 2 * (i - (n - j))) := by rw [← this]
              _ = ζ ^ (4 * j) * (ζ ^ (4 + 6 * M) * (ζ ^ 2) ^ (i - (n - j))) := by ring
      have htailQ_split :
          qPoch (ζ ^ (4 * (n - j + 1))) (ζ ^ 4) (n - 1 - (n - j)) =
          qPoch (A2 * ζ ^ (2 - ((2 * M : ℕ) : ℤ))) (ζ ^ 4) s *
          qPoch (ζ ^ (4 * (n - j + s + 1))) (ζ ^ 4) (n - 1 - (n - j + s)) := by
        have h1 : n - 1 - (n - j) = s + (n - 1 - (n - j + s)) := by omega
        rw [h1, qPoch_add]
        congr 1
        · congr 1
          rw [hA2_eq, ← zpow_add₀ hζ_ne]
          have hexp : ((4 + 6 * M : ℕ) : ℤ) + (2 - ((2 * M : ℕ) : ℤ)) = ((6 + 4 * M : ℕ) : ℤ) := by
            push_cast; ring
          rw [hexp, zpow_natCast]
          have : 4 * (n - j + 1) = 2 * n + (6 + 4 * M) := by omega
          calc ζ ^ (4 * (n - j + 1)) = ζ ^ (2 * n + (6 + 4 * M)) := by rw [this]
            _ = (ζ ^ n) ^ 2 * ζ ^ (6 + 4 * M) := by ring
            _ = ζ ^ (6 + 4 * M) := by rw [hζn, one_pow, one_mul]
        · congr 1
          have : 4 * (n - j + 1) + 4 * s = 4 * (n - j + s + 1) := by ring
          calc ζ ^ (4 * (n - j + 1)) * (ζ ^ 4) ^ s = ζ ^ (4 * (n - j + 1) + 4 * s) := by ring
            _ = ζ ^ (4 * (n - j + s + 1)) := by rw [this]
      have htailD_split :
          ∏ i ∈ Finset.Ico (n - j) (n - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) =
          (qPoch (ζ ^ 4) (ζ ^ 4) s * qPoch (A2 * ζ ^ (4 + 2 * M)) (ζ ^ 4) s) *
          ∏ i ∈ Finset.Ico (n - j + s) (n - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) := by
        rw [← Finset.prod_Ico_consecutive _ (by omega : n - j ≤ n - j + s) (by omega : n - j + s ≤ n - 1)]
        congr 1
        rw [Finset.prod_mul_distrib]
        congr 1
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - (n - j)) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨n - j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            dsimp only [u]
            have : 4 * j + 4 * (i + 1) = 4 * n + 4 + 4 * (i - (n - j)) := by omega
            calc ζ ^ (4 * j) * ζ ^ (4 * (i + 1)) = ζ ^ (4 * j + 4 * (i + 1)) := by rw [← pow_add]
              _ = ζ ^ (4 * n + 4 + 4 * (i - (n - j))) := by rw [this]
              _ = (ζ ^ n) ^ 4 * (ζ ^ 4 * (ζ ^ 4) ^ (i - (n - j))) := by ring
              _ = ζ ^ 4 * (ζ ^ 4) ^ (i - (n - j)) := by rw [hζn, one_pow, one_mul]
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - (n - j)) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro v hv; rw [mem_range] at hv; exact ⟨n - j + v, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            rw [hA2_eq, zpow_natCast]
            apply mul_left_cancel₀ hu_ne
            rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
            dsimp only [u]
            have : 4 * j + (4 + 6 * M) + (4 + 2 * M) + 4 * (i - (n - j)) = 4 * (i + 1) := by omega
            calc ζ ^ (4 * (i + 1))
                = ζ ^ (4 * j + (4 + 6 * M) + (4 + 2 * M) + 4 * (i - (n - j))) := by rw [← this]
              _ = ζ ^ (4 * j) * (ζ ^ (4 + 6 * M) * ζ ^ (4 + 2 * M) * (ζ ^ 4) ^ (i - (n - j))) := by ring
      -- Nonzero checks for the 4 denominators of `termS A2 ζ M s`:
      have h1A2_ne : 1 - A2 ≠ 0 := by
        rw [hA2_eq]
        exact heven_ne _ (by push_cast; omega) ⟨2 + 3 * M, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
      have hD1_ne : qPoch (ζ ^ 4) (ζ ^ 4) s ≠ 0 := by
        unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [show ζ ^ 4 * (ζ ^ 4) ^ i = ζ ^ (4 * (i + 1)) by ring]
        exact h4_ne (i + 1) (by omega) (by omega)
      have hD2_ne : qPoch (A2 * ζ ^ (2 - ((2 * M : ℕ) : ℤ))) (ζ ^ 4) s ≠ 0 := by
        unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA2_eq, ← zpow_add₀ hζ_ne, ← pow_mul, ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
        exact heven_ne _ (by push_cast; omega) ⟨3 + 2 * M + 2 * i, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
      have hD3_ne : qPoch (A2 * ζ ^ (4 + 2 * M)) (ζ ^ 4) s ≠ 0 := by
        unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA2_eq, zpow_natCast]
        have hpow : ζ ^ (4 + 6 * M) * ζ ^ (4 + 2 * M) * (ζ ^ 4) ^ i = ζ ^ (4 * (2 + 2 * M + i)) := by ring
        rw [hpow]
        exact h4_ne (2 + 2 * M + i) (by omega) (by omega)
      have hqi_rel : qInt ζ (6 * (n - j + s) + 1) * (1 - A2) =
          qInt ζ (6 * (n - j) + 1) * (1 - A2 * ζ ^ (6 * s)) := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hζ1.symm)
        rw [mul_right_comm (qInt ζ (6 * (n - j + s) + 1)), qInt_mul_one_sub,
          mul_right_comm (qInt ζ (6 * (n - j) + 1)), qInt_mul_one_sub]
        have h6nj : ζ ^ (6 * (n - j) + 1) = A2 := by
          rw [hA2_eq, zpow_natCast]
          have : 6 * (n - j) + 1 = 3 * n + (4 + 6 * M) := by omega
          rw [this, pow_add, mul_comm 3 n, pow_mul, hζn, one_pow, one_mul]
        have h6njs : ζ ^ (6 * (n - j + s) + 1) = A2 * ζ ^ (6 * s) := by
          rw [show 6 * (n - j + s) + 1 = (6 * (n - j) + 1) + 6 * s by ring, pow_add, h6nj]
        rw [h6nj, h6njs]; ring
      have hpow_rel : ζ ^ (3 * (n - j + s) * (n - j + s)) =
          ζ ^ (3 * (n - j) * (n - j)) * ζ ^ (3 * s * s) * (A2 / ζ) ^ s := by
        have h1 : A2 / ζ = ζ ^ (3 + 6 * M) := by
          rw [hA2_eq, zpow_natCast, show 4 + 6 * M = (3 + 6 * M) + 1 by omega, pow_succ,
            mul_div_cancel_right₀ _ hζ_ne]
        rw [h1, ← pow_mul, ← pow_add, ← pow_add]
        have : 3 * (n - j + s) * (n - j + s) + 3 * n * s =
            3 * (n - j) * (n - j) + 3 * s * s + (3 + 6 * M) * s + 6 * n * s := by
          have hnj_z : ((n - j : ℕ) : ℤ) = (n : ℤ) - j := Nat.cast_sub (by omega)
          have h2M_z : 2 * (M : ℤ) + 2 * (j : ℤ) = (n : ℤ) - 1 := by omega
          zify; rw [hnj_z]; nlinarith [h2M_z]
        apply mul_right_cancel₀ (pow_ne_zero (3 * n * s) hζ_ne)
        have h3ns : ζ ^ (3 * n * s) = 1 := by
          rw [show 3 * n * s = n * (3 * s) by ring, pow_mul, hζn, one_pow]
        have h6ns : ζ ^ (6 * n * s) = 1 := by
          rw [show 6 * n * s = n * (6 * s) by ring, pow_mul, hζn, one_pow]
        rw [← pow_add, this, pow_add, h6ns, mul_one, h3ns, mul_one]
      unfold termS
      rw [hqp_split, hsym_split, htailQ_split, htailD_split, hpow_rel, pow_add (-1 : ℂ) (n - j) s]
      have hqi_div : qInt ζ (6 * (n - j + s) + 1) =
          qInt ζ (6 * (n - j) + 1) * ((1 - A2 * ζ ^ (6 * s)) / (1 - A2)) := by
        rw [← mul_div_assoc, eq_div_iff h1A2_ne]; exact hqi_rel
      rw [hqi_div]
      generalize ∏ i ∈ (range (n - j)).erase H, (1 - ζ ^ (1 + 2 * i)) = g_qp
      generalize qPoch (ζ ^ (4 * (n - j + s + 1))) (ζ ^ 4) (n - 1 - (n - j + s)) = g_tq
      generalize ∏ i ∈ (range (n - j)).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) = g_sp
      generalize ∏ i ∈ Finset.Ico (n - j + s) (n - 1),
        ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) = g_td
      generalize qPoch A2 (ζ ^ 2) s = g_s1
      generalize qPoch (ζ ^ (2 + 2 * M)) (ζ ^ 2) s = g_s2
      generalize qPoch (ζ ^ (-((2 * M : ℕ) : ℤ))) (ζ ^ 2) s = g_s3
      generalize qPoch (ζ ^ 4) (ζ ^ 4) s = g_d1 at hD1_ne ⊢
      generalize qPoch (A2 * ζ ^ (2 - ((2 * M : ℕ) : ℤ))) (ζ ^ 4) s = g_d2 at hD2_ne ⊢
      generalize qPoch (A2 * ζ ^ (4 + 2 * M)) (ζ ^ 4) s = g_d3 at hD3_ne ⊢
      generalize 1 - A2 = g_a at h1A2_ne ⊢
      generalize 1 - A2 * ζ ^ (6 * s) = g_a6
      generalize qInt ζ (6 * (n - j) + 1) = g_qi
      generalize (-1 : ℂ) ^ (n - j) = g_mj
      generalize (-1 : ℂ) ^ s = g_ms
      generalize ζ ^ (3 * (n - j) * (n - j)) = g_zj
      generalize ζ ^ (3 * s * s) = g_zs
      generalize (A2 / ζ) ^ s = g_as
      have hden_d : g_d1 * g_d2 * g_d3 ≠ 0 := mul_ne_zero (mul_ne_zero hD1_ne hD2_ne) hD3_ne
      apply mul_right_cancel₀ (mul_ne_zero h1A2_ne hden_d)
      simp only [div_eq_mul_inv]
      calc g_mj * g_ms * (g_qi * (g_a6 * g_a⁻¹)) * (g_qp * g_s2) * g_tq * (g_zj * g_zs * g_as) *
              (g_sp * (g_s3 * g_s1)) * g_td * (g_a * (g_d1 * g_d2 * g_d3))
          = (g_mj * g_ms * g_qi * g_a6 * g_qp * g_s2 * g_tq * g_zj * g_zs * g_as *
              g_sp * g_s3 * g_s1 * g_td * (g_d1 * g_d2 * g_d3)) * (g_a⁻¹ * g_a) := by ring
        _ = g_mj * g_ms * g_qi * g_a6 * g_qp * g_s2 * g_tq * g_zj * g_zs * g_as *
              g_sp * g_s3 * g_s1 * g_td * (g_d1 * g_d2 * g_d3) := by
            rw [inv_mul_cancel₀ h1A2_ne, mul_one]
        _ = (g_mj * g_ms * g_qi * g_a6 * g_qp * g_s2 * g_tq * g_zj * g_zs * g_as *
              g_sp * g_s3 * g_s1 * g_td * (g_d1 * g_d2 * g_d3)) *
              (g_a⁻¹ * g_a) * ((g_d1 * g_d2 * g_d3)⁻¹ * (g_d1 * g_d2 * g_d3)) := by
            rw [inv_mul_cancel₀ h1A2_ne, inv_mul_cancel₀ hden_d, mul_one, mul_one]
        _ = g_mj * g_qi * g_qp * (g_d2 * g_tq) * g_zj * g_sp * (g_d1 * g_d3 * g_td) *
              (g_ms * g_a6 * g_a⁻¹ * (g_s1 * g_s2 * g_s3) * (g_d1 * g_d2 * g_d3)⁻¹ * g_zs * g_as) *
              (g_a * (g_d1 * g_d2 * g_d3)) := by ring
    -- Sum Block 1 and Block 2 via `quad_sum_eval_complex`!
    have hsum1 : ∑ s ∈ range (M + 1), U1 s = U1 0 * rhsS A1 ζ M := by
      rw [Finset.sum_congr rfl hU1_term, ← Finset.mul_sum]
      congr 1
      refine quad_sum_eval_complex hζ_ne M ?_ ?_ ?_ ?_
      · intro i hi1 hi2
        rw [← zpow_natCast]
        exact one_sub_zpow_ne_zero_of_even hn_odd hprim (by omega) ⟨i, by push_cast; ring⟩
          (by omega) (by omega)
      · rw [hA1_eq]
        exact heven_ne _ (by omega) ⟨-(1 + 3 * M), by ring⟩ (abs_le.mpr ⟨by omega, by omega⟩)
      · unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA1_eq, ← zpow_add₀ hζ_ne, ← pow_mul, ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
        exact heven_ne _ (by push_cast; omega) ⟨-4 * M + 2 * i, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
      · unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA1_eq, ← zpow_natCast ζ (4 + 2 * M), ← zpow_add₀ hζ_ne, ← pow_mul,
          ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
        exact heven_ne _ (by push_cast; omega) ⟨1 - 2 * M + 2 * i, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have hsum2 : ∑ s ∈ range (M + 1), U2 s = U2 0 * rhsS A2 ζ M := by
      rw [Finset.sum_congr rfl hU2_term, ← Finset.mul_sum]
      congr 1
      refine quad_sum_eval_complex hζ_ne M ?_ ?_ ?_ ?_
      · intro i hi1 hi2
        rw [← zpow_natCast]
        exact one_sub_zpow_ne_zero_of_even hn_odd hprim (by omega) ⟨i, by push_cast; ring⟩
          (by omega) (by omega)
      · rw [hA2_eq]
        exact heven_ne _ (by push_cast; omega) ⟨2 + 3 * M, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
      · unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA2_eq, ← zpow_add₀ hζ_ne, ← pow_mul, ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
        exact heven_ne _ (by push_cast; omega) ⟨3 + 2 * M + 2 * i, by push_cast; ring⟩
          (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
      · unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        rw [mem_range] at hi
        rw [hA2_eq, zpow_natCast]
        have hpow : ζ ^ (4 + 6 * M) * ζ ^ (4 + 2 * M) * (ζ ^ 4) ^ i = ζ ^ (4 * (2 + 2 * M + i)) := by ring
        rw [hpow]
        exact h4_ne (2 + 2 * M + i) (by omega) (by omega)
    rw [hsum1, hsum2]
    -- Finally, relate `U2 0` and `U1 0` to `U20_ratio_pure` and close!
    have hU20_rel : U2 0 * (qPoch (ζ ^ (2 - 4 * (M : ℤ))) (ζ ^ 4) (2 * M + 1) *
          qPoch (ζ ^ 4) (ζ ^ 4) (2 * M) * qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) (2 * M)) *
          (1 - ζ ^ (-(2 + 6 * (M : ℤ)))) =
        U1 0 * (-(1 - ζ ^ ((4 + 6 * M : ℕ) : ℤ)) *
          (qPoch (ζ ^ 2) (ζ ^ 2) M * qPoch (ζ ^ (-2 : ℤ)) (ζ ^ (-2 : ℤ)) M *
            qPoch (ζ ^ ((2 * M + 2 : ℕ) : ℤ)) (ζ ^ 2) (2 * M + 1) *
            qPoch (ζ ^ (-(6 * (M : ℤ) + 2))) (ζ ^ 2) (2 * M + 1))) := by
      -- Unfold `U1 0` and `U2 0` and match the exact `Ico j (n - j)` product ratios!
      have hU10 : U1 0 = (-1 : ℂ) ^ j * qInt ζ (6 * j + 1) * qPoch ζ (ζ ^ 2) j *
          qPoch (ζ ^ (4 * (j + 1))) (ζ ^ 4) (n - 1 - j) * ζ ^ (3 * j * j) *
          (∏ i ∈ (range j).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i)))) *
          (∏ i ∈ (Finset.Ico j (n - 1)).erase (n - j - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1))))) := by
        dsimp only [U1, restH]; rw [add_zero, if_neg (by omega)]
        rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C, evalAtQ_prod, evalAtQ_prod,
          eval_mul, eval_mul, eval_C, eval_prod, eval_prod]
        congr 1
        · congr 1
          · simp only [map_mul, map_pow, map_neg, map_one, aeval_X]
            have hqi : aeval ζ (qInt (X : Polynomial ℚ) (6 * j + 1)) = qInt ζ (6 * j + 1) := by
              unfold qInt; simp
            have hqp1 : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 2) j) = qPoch ζ (ζ ^ 2) j := by
              unfold qPoch; simp
            have htail : aeval ζ (tailQ n j) = qPoch (ζ ^ (4 * (j + 1))) (ζ ^ 4) (n - 1 - j) := by
              unfold tailQ qPoch; simp
            rw [hqi, hqp1, htail]
          · refine Finset.prod_congr rfl fun i _ => eval_linE_add_inv hu_ne (1 + 2 * i)
        · refine Finset.prod_congr rfl fun i _ => eval_linE_add_inv hu_ne (4 * (i + 1))
      have hU20 : U2 0 = (-1 : ℂ) ^ (n - j) * qInt ζ (6 * (n - j) + 1) *
          (∏ i ∈ (range (n - j)).erase H, (1 - ζ ^ (1 + 2 * i))) *
          qPoch (ζ ^ (4 * (n - j + 1))) (ζ ^ 4) (n - 1 - (n - j)) * ζ ^ (3 * (n - j) * (n - j)) *
          (∏ i ∈ (range (n - j)).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i)))) *
          (∏ i ∈ Finset.Ico (n - j) (n - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1))))) := by
        dsimp only [U2, restB2]; rw [add_zero]
        rw [evalAtQ_mul, evalAtQ_mul, evalAtQ_C, evalAtQ_prod, evalAtQ_tailD,
          eval_mul, eval_mul, eval_C, eval_prod, eval_prod]
        congr 1
        · congr 1
          · simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, aeval_X]
            have hqi : aeval ζ (qInt (X : Polynomial ℚ) (6 * (n - j) + 1)) =
                qInt ζ (6 * (n - j) + 1) := by unfold qInt; simp
            have hqp1 : ∏ i ∈ (range (n - j)).erase H, (1 - ζ * (ζ ^ 2) ^ i) =
                ∏ i ∈ (range (n - j)).erase H, (1 - ζ ^ (1 + 2 * i)) :=
              Finset.prod_congr rfl fun i _ => by congr 1; ring
            have htail : aeval ζ (tailQ n (n - j)) =
                qPoch (ζ ^ (4 * (n - j + 1))) (ζ ^ 4) (n - 1 - (n - j)) := by
              unfold tailQ qPoch; simp
            rw [hqi, hqp1, htail]
          · refine Finset.prod_congr rfl fun i _ => eval_linE_add_inv hu_ne (1 + 2 * i)
        · refine Finset.prod_congr rfl fun i _ => by
            have h8 : 8 * (i + 1) = 2 * (4 * (i + 1)) := by ring
            rw [h8]
            have := eval_linE_add_inv (ζ := ζ) hu_ne (4 * (i + 1))
            rwa [evalAtQ_linE] at this
      -- Split each of the 4 products between `j` and `n - j`:
      have hP1 : ∏ i ∈ (range (n - j)).erase H, (1 - ζ ^ (1 + 2 * i)) =
          qPoch ζ (ζ ^ 2) j * (qPoch (ζ ^ 2) (ζ ^ 2) M * qPoch (ζ ^ (-2 : ℤ)) (ζ ^ (-2 : ℤ)) M) := by
        have hdisj1 : Disjoint (range j) (Finset.Ico j H) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
        have hdisj2 : Disjoint (range j ∪ Finset.Ico j H) (Finset.Ico (H + 1) (n - j)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_union, mem_range, Finset.mem_Ico] at hx1
          rw [Finset.mem_Ico] at hx2; omega
        have hunion : (range (n - j)).erase H =
            (range j ∪ Finset.Ico j H) ∪ Finset.Ico (H + 1) (n - j) := by
          ext x; simp only [Finset.mem_erase, mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1, mul_assoc]
        congr 1
        · unfold qPoch; exact Finset.prod_congr rfl fun i _ => by congr 1; ring
        · rw [mul_comm (qPoch (ζ ^ 2) (ζ ^ 2) M)]
          congr 1
          · unfold qPoch
            refine Finset.prod_bij (fun i _ => H - 1 - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
            · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
            · intro t ht; rw [mem_range] at ht; exact ⟨H - 1 - t, Finset.mem_Ico.mpr (by omega), by omega⟩
            · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
              apply mul_right_cancel₀ (pow_ne_zero (2 * (H - 1 - i) + 2) hζ_ne)
              rw [← zpow_natCast (ζ ^ (-2 : ℤ)), ← zpow_mul, ← zpow_add₀ hζ_ne,
                ← zpow_natCast ζ (2 * (H - 1 - i) + 2), ← zpow_add₀ hζ_ne,
                show (-2 : ℤ) + (-2) * ↑(H - 1 - i) + ↑(2 * (H - 1 - i) + 2) = 0 by push_cast; ring,
                zpow_zero]
              rw [zpow_natCast, ← pow_add, show (1 + 2 * i) + (2 * (H - 1 - i) + 2) = n by omega, hζn]
          · unfold qPoch
            refine Finset.prod_bij (fun i _ => i - (H + 1)) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
            · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
            · intro t ht; rw [mem_range] at ht; exact ⟨H + 1 + t, Finset.mem_Ico.mpr (by omega), by omega⟩
            · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
              have : 1 + 2 * i = n + 2 + 2 * (i - (H + 1)) := by omega
              calc ζ ^ (1 + 2 * i) = ζ ^ (n + 2 + 2 * (i - (H + 1))) := by rw [this]
                _ = ζ ^ n * (ζ ^ 2 * (ζ ^ 2) ^ (i - (H + 1))) := by ring
                _ = ζ ^ 2 * (ζ ^ 2) ^ (i - (H + 1)) := by rw [hζn, one_mul]
      have hP23 : ∏ i ∈ (range (n - j)).erase t0,
            ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) =
          (∏ i ∈ (range j).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i)))) *
          (qPoch (ζ ^ (-(6 * (M : ℤ) + 2))) (ζ ^ 2) (2 * M + 1) *
            qPoch (ζ ^ ((2 * M + 2 : ℕ) : ℤ)) (ζ ^ 2) (2 * M + 1)) := by
        have hdisj : Disjoint ((range j).erase t0) (Finset.Ico j (n - j)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have := (Finset.mem_erase.mp hx1).2; rw [mem_range] at this
          rw [Finset.mem_Ico] at hx2; omega
        have hunion : (range (n - j)).erase t0 = (range j).erase t0 ∪ Finset.Ico j (n - j) := by
          ext x; simp only [Finset.mem_erase, mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        rw [Finset.prod_mul_distrib]
        congr 1
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro s hs; rw [mem_range] at hs; exact ⟨j + s, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            have hA1' : ζ ^ (-(6 * (M : ℤ) + 2)) = A1 := by rw [hA1_eq]; congr 1; ring
            rw [hA1']; dsimp only [u, A1]
            have : 4 * j + (1 + 2 * i) = (6 * j + 1) + 2 * (i - j) := by omega
            calc ζ ^ (4 * j) * ζ ^ (1 + 2 * i) = ζ ^ (4 * j + (1 + 2 * i)) := by rw [← pow_add]
              _ = ζ ^ ((6 * j + 1) + 2 * (i - j)) := by rw [this]
              _ = ζ ^ (6 * j + 1) * (ζ ^ 2) ^ (i - j) := by ring
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro s hs; rw [mem_range] at hs; exact ⟨j + s, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            rw [zpow_natCast]
            apply mul_left_cancel₀ hu_ne
            rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
            dsimp only [u]
            have : 4 * j + (2 * M + 2) + 2 * (i - j) = (1 + 2 * i) + n := by omega
            calc ζ ^ (1 + 2 * i) = ζ ^ (1 + 2 * i) * ζ ^ n := by rw [hζn, mul_one]
              _ = ζ ^ ((1 + 2 * i) + n) := by rw [← pow_add]
              _ = ζ ^ (4 * j + (2 * M + 2) + 2 * (i - j)) := by rw [← this]
              _ = ζ ^ (4 * j) * (ζ ^ (2 * M + 2) * (ζ ^ 2) ^ (i - j)) := by ring
      have hQ1 : qPoch (ζ ^ (4 * (j + 1))) (ζ ^ 4) (n - 1 - j) =
          qPoch (ζ ^ (2 - 4 * (M : ℤ))) (ζ ^ 4) (2 * M + 1) *
          qPoch (ζ ^ (4 * (n - j + 1))) (ζ ^ 4) (n - 1 - (n - j)) := by
        have h1 : n - 1 - j = (2 * M + 1) + (n - 1 - (n - j)) := by omega
        rw [h1, qPoch_add]
        congr 1
        · congr 1
          apply mul_right_cancel₀ (pow_ne_zero (4 * M) hζ_ne)
          rw [zpow_sub₀ hζ_ne, zpow_ofNat, zpow_mul, zpow_ofNat, zpow_natCast, ← pow_mul,
            div_mul_cancel₀ _ (pow_ne_zero _ hζ_ne)]
          have : 4 * (j + 1) + 4 * M = 2 * n + 2 := by omega
          calc ζ ^ (4 * (j + 1)) * ζ ^ (4 * M) = ζ ^ (4 * (j + 1) + 4 * M) := by rw [← pow_add]
            _ = ζ ^ (2 * n + 2) := by rw [this]
            _ = (ζ ^ n) ^ 2 * ζ ^ 2 := by ring
            _ = ζ ^ 2 := by rw [hζn, one_pow, one_mul]
        · congr 1
          have : 4 * (j + 1) + 4 * (2 * M + 1) = 4 * (n - j + 1) := by omega
          calc ζ ^ (4 * (j + 1)) * (ζ ^ 4) ^ (2 * M + 1) = ζ ^ (4 * (j + 1) + 4 * (2 * M + 1)) := by ring
            _ = ζ ^ (4 * (n - j + 1)) := by rw [this]
      have hQ23 : ∏ i ∈ (Finset.Ico j (n - 1)).erase (n - j - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) =
          (qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) (2 * M) * qPoch (ζ ^ 4) (ζ ^ 4) (2 * M)) *
          ∏ i ∈ Finset.Ico (n - j) (n - 1),
            ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) := by
        have hdisj : Disjoint (Finset.Ico j (n - j - 1)) (Finset.Ico (n - j) (n - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_Ico] at hx1 hx2; omega
        have hunion : (Finset.Ico j (n - 1)).erase (n - j - 1) =
            Finset.Ico j (n - j - 1) ∪ Finset.Ico (n - j) (n - 1) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_union]; omega
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        rw [Finset.prod_mul_distrib]
        congr 1
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro s hs; rw [mem_range] at hs; exact ⟨j + s, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            apply mul_right_cancel₀ (pow_ne_zero (8 * M) hζ_ne)
            rw [mul_right_comm (ζ ^ (-(8 * (M : ℤ)))), zpow_neg, zpow_mul, zpow_ofNat,
              zpow_natCast, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_mul]
            dsimp only [u]
            have : 4 * j + 4 * (i + 1) + 8 * M = 4 * n + 4 * (i - j) := by omega
            calc ζ ^ (4 * j) * ζ ^ (4 * (i + 1)) * ζ ^ (8 * M)
                = ζ ^ (4 * j + 4 * (i + 1) + 8 * M) := by rw [← pow_add, ← pow_add]
              _ = ζ ^ (4 * n + 4 * (i - j)) := by rw [this]
              _ = (ζ ^ n) ^ 4 * (ζ ^ 4) ^ (i - j) := by ring
              _ = (ζ ^ 4) ^ (i - j) := by rw [hζn, one_pow, one_mul]
        · unfold qPoch
          refine Finset.prod_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [mem_range]; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro s hs; rw [mem_range] at hs; exact ⟨j + s, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi; congr 1
            apply mul_left_cancel₀ hu_ne
            rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
            dsimp only [u]
            have : 4 * (i + 1) = 4 * j + 4 + 4 * (i - j) := by omega
            calc ζ ^ (4 * (i + 1)) = ζ ^ (4 * j + 4 + 4 * (i - j)) := by rw [this]
              _ = ζ ^ (4 * j) * (ζ ^ 4 * (ζ ^ 4) ^ (i - j)) := by ring
      have hsign : (-1 : ℂ) ^ (n - j) = -(-1 : ℂ) ^ j := by
        have h1 : (n - j) + j = n := by omega
        have h2 : (-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j = -1 := by
          rw [← pow_add, h1]
          have : n = 2 * H + 1 := by omega
          rw [this, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        calc (-1 : ℂ) ^ (n - j) = (-1 : ℂ) ^ (n - j) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by
              rw [← sq, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, mul_one]
          _ = ((-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j := by ring
          _ = -(-1 : ℂ) ^ j := by rw [h2]; ring
      have hsq_eq : ζ ^ (3 * (n - j) * (n - j)) = ζ ^ (3 * j * j) := by
        have : 3 * (n - j) * (n - j) + 6 * n * j = 3 * j * j + 3 * n * n := by
          have hnj_z : ((n - j : ℕ) : ℤ) = (n : ℤ) - j := Nat.cast_sub (by omega)
          zify; rw [hnj_z]; ring
        apply mul_right_cancel₀ (pow_ne_zero (6 * n * j) hζ_ne)
        have h6 : ζ ^ (6 * n * j) = 1 := by
          rw [show 6 * n * j = n * (6 * j) by ring, pow_mul, hζn, one_pow]
        have h3 : ζ ^ (3 * n * n) = 1 := by
          rw [show 3 * n * n = n * (3 * n) by ring, pow_mul, hζn, one_pow]
        rw [← pow_add, this, pow_add, h3, mul_one, h6, mul_one]
      have hqi_rel : qInt ζ (6 * (n - j) + 1) * (1 - ζ ^ (-(2 + 6 * (M : ℤ)))) =
          qInt ζ (6 * j + 1) * (1 - ζ ^ ((4 + 6 * M : ℕ) : ℤ)) := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hζ1.symm)
        rw [mul_right_comm (qInt ζ (6 * (n - j) + 1)), qInt_mul_one_sub,
          mul_right_comm (qInt ζ (6 * j + 1)), qInt_mul_one_sub]
        have h1 : ζ ^ (6 * j + 1) = ζ ^ (-(2 + 6 * (M : ℤ))) := hA1_eq
        have h2 : ζ ^ (6 * (n - j) + 1) = ζ ^ ((4 + 6 * M : ℕ) : ℤ) := by
          rw [zpow_natCast]
          have : 6 * (n - j) + 1 = 3 * n + (4 + 6 * M) := by omega
          rw [this, pow_add, mul_comm 3 n, pow_mul, hζn, one_pow, one_mul]
        rw [h1, h2]; ring
      rw [hU10, hU20, hP1, hP23, hQ1, hQ23, hsign, hsq_eq]
      generalize qPoch ζ (ζ ^ 2) j = g1
      generalize qPoch (ζ ^ (4 * (n - j + 1))) (ζ ^ 4) (n - 1 - (n - j)) = g2
      generalize ∏ i ∈ (range j).erase t0, ((1 - u * ζ ^ (1 + 2 * i)) * (1 - u⁻¹ * ζ ^ (1 + 2 * i))) = g3
      generalize ∏ i ∈ Finset.Ico (n - j) (n - 1),
        ((1 - u * ζ ^ (4 * (i + 1))) * (1 - u⁻¹ * ζ ^ (4 * (i + 1)))) = g4
      generalize qPoch (ζ ^ 2) (ζ ^ 2) M = gP1a
      generalize qPoch (ζ ^ (-2 : ℤ)) (ζ ^ (-2 : ℤ)) M = gP1b
      generalize qPoch (ζ ^ ((2 * M + 2 : ℕ) : ℤ)) (ζ ^ 2) (2 * M + 1) = gP2
      generalize qPoch (ζ ^ (-(6 * (M : ℤ) + 2))) (ζ ^ 2) (2 * M + 1) = gP3
      generalize qPoch (ζ ^ (2 - 4 * (M : ℤ))) (ζ ^ 4) (2 * M + 1) = gQ1
      generalize qPoch (ζ ^ 4) (ζ ^ 4) (2 * M) = gQ2
      generalize qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) (2 * M) = gQ3
      calc (-(-1 : ℂ) ^ j * qInt ζ (6 * (n - j) + 1) * (g1 * (gP1a * gP1b)) * g2 * ζ ^ (3 * j * j) *
            (g3 * (gP3 * gP2)) * g4) * (gQ1 * gQ2 * gQ3) * (1 - ζ ^ (-(2 + 6 * (M : ℤ))))
          = -((-1 : ℂ) ^ j * g1 * g2 * ζ ^ (3 * j * j) * g3 * g4 * gP1a * gP1b * gP2 * gP3 *
            gQ1 * gQ2 * gQ3) * (qInt ζ (6 * (n - j) + 1) * (1 - ζ ^ (-(2 + 6 * (M : ℤ))))) := by ring
        _ = -((-1 : ℂ) ^ j * g1 * g2 * ζ ^ (3 * j * j) * g3 * g4 * gP1a * gP1b * gP2 * gP3 *
            gQ1 * gQ2 * gQ3) * (qInt ζ (6 * j + 1) * (1 - ζ ^ ((4 + 6 * M : ℕ) : ℤ))) := by rw [hqi_rel]
        _ = (-1 : ℂ) ^ j * qInt ζ (6 * j + 1) * g1 * (gQ1 * g2) * ζ ^ (3 * j * j) * g3 *
            (gQ3 * gQ2 * g4) * (-(1 - ζ ^ ((4 + 6 * M : ℕ) : ℤ)) * (gP1a * gP1b * gP2 * gP3)) := by ring
    -- Match `rhsS A1 ζ M` and `rhsS A2 ζ M` with `U20_ratio_pure`, and `(u - u⁻¹) / u = 1 - ζ^(4+8M)`!
    have hrhs1_eq : rhsS A1 ζ M =
        qPoch (ζ ^ (-(2 + 4 * (M : ℤ)))) (ζ ^ (-4 : ℤ)) ((M + 1) / 2) /
        qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) ((M + 1) / 2) := by
      unfold rhsS
      have h1 : A1 * ζ ^ (2 * M) = ζ ^ (-(2 + 4 * (M : ℤ))) := by
        rw [hA1_eq, ← zpow_natCast ζ (2 * M), ← zpow_add₀ hζ_ne]; congr 1; push_cast; ring
      have h2 : A1 * ζ ^ (2 - ((2 * M : ℕ) : ℤ)) = ζ ^ (-(8 * (M : ℤ))) := by
        rw [hA1_eq, ← zpow_add₀ hζ_ne]; congr 1; push_cast; ring
      have h3 : (ζ ^ 4)⁻¹ = ζ ^ (-4 : ℤ) := by rw [zpow_neg, zpow_ofNat]
      rw [h1, h2, h3]
    have hrhs2_eq : rhsS A2 ζ M =
        qPoch (ζ ^ ((4 + 8 * M : ℕ) : ℤ)) (ζ ^ (-4 : ℤ)) ((M + 1) / 2) /
        qPoch (ζ ^ ((6 + 4 * M : ℕ) : ℤ)) (ζ ^ 4) ((M + 1) / 2) := by
      unfold rhsS
      have h1 : A2 * ζ ^ (2 * M) = ζ ^ ((4 + 8 * M : ℕ) : ℤ) := by
        rw [hA2_eq, ← zpow_natCast ζ (2 * M), ← zpow_add₀ hζ_ne]; congr 1; push_cast; ring
      have h2 : A2 * ζ ^ (2 - ((2 * M : ℕ) : ℤ)) = ζ ^ ((6 + 4 * M : ℕ) : ℤ) := by
        rw [hA2_eq, ← zpow_add₀ hζ_ne]; congr 1; push_cast; ring
      have h3 : (ζ ^ 4)⁻¹ = ζ ^ (-4 : ℤ) := by rw [zpow_neg, zpow_ofNat]
      rw [h1, h2, h3]
    have hu_rel : u - u⁻¹ = u * (1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ)) := by
      have h8j : u⁻¹ * u⁻¹ = ζ ^ ((4 + 8 * M : ℕ) : ℤ) := by
        rw [zpow_natCast]
        apply mul_right_cancel₀ (pow_ne_zero (8 * j) hζ_ne)
        dsimp only [u]
        have h1 : (ζ ^ (4 * j))⁻¹ * (ζ ^ (4 * j))⁻¹ * ζ ^ (8 * j) = 1 := by
          have : ζ ^ (8 * j) = ζ ^ (4 * j) * ζ ^ (4 * j) := by ring
          rw [this]; field_simp [pow_ne_zero (4 * j) hζ_ne]
        rw [h1, ← pow_add, show 4 + 8 * M + 8 * j = 4 * n by omega,
          mul_comm 4 n, pow_mul, hζn, one_pow]
      rw [← h8j, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
    have hpure := U20_ratio_pure hζ_ne M (fun k hk1 hk2 hk3 => heven_ne k hk1 hk2 (by omega))
    -- Nonzero checks for the denominators of `hU20_rel` and `hpure`:
    have hd_a : 1 - ζ ^ (-(2 + 6 * (M : ℤ))) ≠ 0 :=
      heven_ne _ (by omega) ⟨-(1 + 3 * M), by ring⟩ (abs_le.mpr ⟨by omega, by omega⟩)
    have hd_q1 : qPoch (ζ ^ (2 - 4 * (M : ℤ))) (ζ ^ 4) (2 * M + 1) ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [mem_range] at hi
      rw [← pow_mul, ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
      exact heven_ne _ (by push_cast; omega) ⟨1 - 2 * M + 2 * i, by push_cast; ring⟩
        (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have hd_q2 : qPoch (ζ ^ 4) (ζ ^ 4) (2 * M) ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [mem_range] at hi
      rw [show ζ ^ 4 * (ζ ^ 4) ^ i = ζ ^ (4 * (i + 1)) by ring]
      exact h4_ne (i + 1) (by omega) (by omega)
    have hd_q3 : qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) (2 * M) ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [mem_range] at hi
      rw [← pow_mul, ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
      exact heven_ne _ (by push_cast; omega) ⟨-4 * M + 2 * i, by push_cast; ring⟩
        (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have hd_r2 : qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) ((M + 1) / 2) ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [mem_range] at hi
      rw [← pow_mul, ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
      exact heven_ne _ (by push_cast; omega) ⟨-4 * M + 2 * i, by push_cast; ring⟩
        (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have hd_r3 : qPoch (ζ ^ ((4 + 8 * M : ℕ) : ℤ)) (ζ ^ (-4 : ℤ)) ((M + 1) / 2) ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [mem_range] at hi
      rw [← zpow_natCast (ζ ^ (-4 : ℤ)) i, ← zpow_mul, ← zpow_add₀ hζ_ne]
      exact heven_ne _ (by push_cast; omega) ⟨2 + 4 * M - 2 * i, by push_cast; ring⟩
        (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have hd_r4 : qPoch (ζ ^ ((6 + 4 * M : ℕ) : ℤ)) (ζ ^ 4) ((M + 1) / 2) ≠ 0 := by
      unfold qPoch; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      rw [mem_range] at hi
      rw [← pow_mul, ← zpow_natCast ζ (4 * i), ← zpow_add₀ hζ_ne]
      exact heven_ne _ (by push_cast; omega) ⟨3 + 2 * M + 2 * i, by push_cast; ring⟩
        (abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have hU20_eq : U2 0 = U1 0 *
        (-(1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ)) * rhsS A1 ζ M / rhsS A2 ζ M) := by
      rw [hrhs1_eq, hrhs2_eq, ← hpure]
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_q1 hd_q2) hd_q3) hd_a)
      have hL : U2 0 * (qPoch (ζ ^ (2 - 4 * (M : ℤ))) (ζ ^ 4) (2 * M + 1) *
            qPoch (ζ ^ 4) (ζ ^ 4) (2 * M) * qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) (2 * M) *
            (1 - ζ ^ (-(2 + 6 * (M : ℤ))))) =
          U1 0 * (-(1 - ζ ^ ((4 + 6 * M : ℕ) : ℤ)) *
            (qPoch (ζ ^ 2) (ζ ^ 2) M * qPoch (ζ ^ (-2 : ℤ)) (ζ ^ (-2 : ℤ)) M *
              qPoch (ζ ^ ((2 * M + 2 : ℕ) : ℤ)) (ζ ^ 2) (2 * M + 1) *
              qPoch (ζ ^ (-(6 * (M : ℤ) + 2))) (ζ ^ 2) (2 * M + 1))) := by
        rw [← mul_assoc]; exact hU20_rel
      rw [hL]
      generalize qPoch (ζ ^ 2) (ζ ^ 2) M = g1
      generalize qPoch (ζ ^ (-2 : ℤ)) (ζ ^ (-2 : ℤ)) M = g2
      generalize qPoch (ζ ^ ((2 * M + 2 : ℕ) : ℤ)) (ζ ^ 2) (2 * M + 1) = g3
      generalize qPoch (ζ ^ (-(6 * (M : ℤ) + 2))) (ζ ^ 2) (2 * M + 1) = g4
      generalize qPoch (ζ ^ (2 - 4 * (M : ℤ))) (ζ ^ 4) (2 * M + 1) = g5 at hd_q1 ⊢
      generalize qPoch (ζ ^ 4) (ζ ^ 4) (2 * M) = g6 at hd_q2 ⊢
      generalize qPoch (ζ ^ (-(8 * (M : ℤ)))) (ζ ^ 4) (2 * M) = g7 at hd_q3 ⊢
      generalize 1 - ζ ^ (-(2 + 6 * (M : ℤ))) = ga at hd_a ⊢
      generalize 1 - ζ ^ ((4 + 6 * M : ℕ) : ℤ) = gb
      have h567 : g5 * g6 * g7 ≠ 0 := mul_ne_zero (mul_ne_zero hd_q1 hd_q2) hd_q3
      simp only [div_eq_mul_inv]
      calc U1 0 * (-gb * (g1 * g2 * g3 * g4))
          = U1 0 * (-gb * (g1 * g2 * g3 * g4)) * (ga⁻¹ * ga) * ((g5 * g6 * g7)⁻¹ * (g5 * g6 * g7)) := by
            rw [inv_mul_cancel₀ hd_a, inv_mul_cancel₀ h567, mul_one, mul_one]
        _ = U1 0 * (-gb * ga⁻¹ * (g1 * g2 * g3 * g4) * (g5 * g6 * g7)⁻¹) * (g5 * g6 * g7 * ga) := by ring
    have hrhs2_ne : rhsS A2 ζ M ≠ 0 := by
      rw [hrhs2_eq]; exact div_ne_zero hd_r3 hd_r4
    rw [hU20_eq, hu_rel]
    calc (n : ℂ) * ζ⁻¹ * (u * (1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ))) * (U1 0 * rhsS A1 ζ M) +
          (n : ℂ) * ζ⁻¹ * u * (U1 0 * (-(1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ)) * rhsS A1 ζ M / rhsS A2 ζ M) * rhsS A2 ζ M)
        = (n : ℂ) * ζ⁻¹ * (u * (1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ))) * (U1 0 * rhsS A1 ζ M) +
          (n : ℂ) * ζ⁻¹ * u * (U1 0 * (-(1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ)) * rhsS A1 ζ M / rhsS A2 ζ M * rhsS A2 ζ M)) := by ring
      _ = (n : ℂ) * ζ⁻¹ * (u * (1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ))) * (U1 0 * rhsS A1 ζ M) +
          (n : ℂ) * ζ⁻¹ * u * (U1 0 * (-(1 - ζ ^ ((4 + 8 * M : ℕ) : ℤ)) * rhsS A1 ζ M)) := by
          rw [div_mul_cancel₀ _ hrhs2_ne]
      _ = 0 := by ring

/-- **Combined Lemma 3.2 (Pole cancellation for `N_poly n = N_L n - N_R n`):**
For every `n > 1`, `n % 4 = 1`, and `(n + 3) / 4 ≤ j ≤ (n - 1) / 2`,
`(X - C (ζ^(4*j) + (ζ^(4*j))⁻¹))^2` divides `derivQAt ζ (N_poly n)`. -/
theorem X_sub_C_sq_dvd_derivQAt_N_poly {n j : ℕ} (hn1 : 1 < n) (hn4 : n % 4 = 1)
    (hj1 : (n + 3) / 4 ≤ j) (hj2 : j ≤ (n - 1) / 2) :
    (X - C ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j) +
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (4 * j))⁻¹)) ^ 2 ∣
      derivQAt (Complex.exp (2 * Real.pi * Complex.I / n)) (N_poly n) := by
  unfold N_poly
  rw [derivQAt_sub]
  exact dvd_sub (X_sub_C_sq_dvd_derivQAt_N_L hn1 hn4 hj1 hj2)
    (X_sub_C_sq_dvd_derivQAt_N_R hn1 hn4 hj1 hj2)

end LPartResidue

end GuoWang
