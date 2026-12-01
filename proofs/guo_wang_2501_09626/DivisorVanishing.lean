import GuoWang.QSeries
import GuoWang.TerminatingIdentities

open Finset Polynomial

namespace GuoWang

section RatCongruence

/-- `ratCongrZero M f` means `f ∈ ℚ(q)` can be written as `P / Q` with `Q ≠ 0`, `IsCoprime Q M`,
and `M ∣ P`. This is the standard definition of `f ≡ 0 (mod M(q))` for rational functions. -/
def ratCongrZero (M : Polynomial ℚ) (f : RatFunc ℚ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧ IsCoprime Q M ∧ M ∣ P ∧
    f = algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) Q

lemma ratCongrZero_zero (M : Polynomial ℚ) : ratCongrZero M 0 :=
  ⟨0, 1, one_ne_zero, isCoprime_one_left, dvd_zero M, by simp⟩

lemma ratCongrZero_add {M : Polynomial ℚ} {f g : RatFunc ℚ}
    (hf : ratCongrZero M f) (hg : ratCongrZero M g) : ratCongrZero M (f + g) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, hcop₁, hd₁, rfl⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, hcop₂, hd₂, rfl⟩
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, hcop₁.mul_left hcop₂,
    dvd_add (dvd_mul_of_dvd_left hd₁ Q₂) (dvd_mul_of_dvd_left hd₂ Q₁), ?_⟩
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₁
  have h2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₂
  simp only [map_add, map_mul]
  field_simp [h1, h2]

lemma ratCongrZero_sub {M : Polynomial ℚ} {f g : RatFunc ℚ}
    (hf : ratCongrZero M f) (hg : ratCongrZero M g) : ratCongrZero M (f - g) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, hcop₁, hd₁, rfl⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, hcop₂, hd₂, rfl⟩
  refine ⟨P₁ * Q₂ - P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, hcop₁.mul_left hcop₂,
    dvd_sub (dvd_mul_of_dvd_left hd₁ Q₂) (dvd_mul_of_dvd_left hd₂ Q₁), ?_⟩
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₁
  have h2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₂
  simp only [map_sub, map_mul]
  field_simp [h1, h2]

lemma ratCongrZero_sum {ι : Type*} {M : Polynomial ℚ} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, ratCongrZero M (f i)) : ratCongrZero M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using ratCongrZero_zero M
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact ratCongrZero_add (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- Chinese Remainder Theorem for `ratCongrZero`. -/
lemma ratCongrZero_mul {M₁ M₂ : Polynomial ℚ} {f : RatFunc ℚ}
    (hcopM : IsCoprime M₁ M₂)
    (h1 : ratCongrZero M₁ f) (h2 : ratCongrZero M₂ f) :
    ratCongrZero (M₁ * M₂) f := by
  rcases h1 with ⟨P₁, Q₁, hQ₁, hcop₁, hd₁, hf₁⟩
  rcases h2 with ⟨P₂, Q₂, hQ₂, hcop₂, hd₂, hf₂⟩
  have hfn : f = algebraMap (Polynomial ℚ) (RatFunc ℚ) f.num /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom := (RatFunc.num_div_denom f).symm
  have hfd_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hcop_nd : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
  have hcross1 : f.num * Q₁ = P₁ * f.denom := by
    have h := hfn.symm.trans hf₁
    have hQ1' : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₁
    have hfd' : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfd_ne
    have hm : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * Q₁) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (P₁ * f.denom) := by
      simp only [map_mul]
      exact (div_eq_div_iff hfd' hQ1').mp h
    exact IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hm
  have hcross2 : f.num * Q₂ = P₂ * f.denom := by
    have h := hfn.symm.trans hf₂
    have hQ2' : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ₂
    have hfd' : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfd_ne
    have hm : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * Q₂) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (P₂ * f.denom) := by
      simp only [map_mul]
      exact (div_eq_div_iff hfd' hQ2').mp h
    exact IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hm
  have hd_num1 : M₁ ∣ f.num := by
    have : M₁ ∣ f.num * Q₁ := hcross1 ▸ dvd_mul_of_dvd_left hd₁ f.denom
    exact hcop₁.symm.dvd_of_dvd_mul_right this
  have hd_num2 : M₂ ∣ f.num := by
    have : M₂ ∣ f.num * Q₂ := hcross2 ▸ dvd_mul_of_dvd_left hd₂ f.denom
    exact hcop₂.symm.dvd_of_dvd_mul_right this
  have hcop_d1 : IsCoprime f.denom M₁ := by
    have hfd_dvd : f.denom ∣ Q₁ :=
      hcop_nd.symm.dvd_of_dvd_mul_left ⟨P₁, by linear_combination hcross1⟩
    rcases hcop₁ with ⟨a, b, hab⟩
    rcases hfd_dvd with ⟨c, rfl⟩
    exact ⟨a * c, b, by linear_combination hab⟩
  have hcop_d2 : IsCoprime f.denom M₂ := by
    have hfd_dvd : f.denom ∣ Q₂ :=
      hcop_nd.symm.dvd_of_dvd_mul_left ⟨P₂, by linear_combination hcross2⟩
    rcases hcop₂ with ⟨a, b, hab⟩
    rcases hfd_dvd with ⟨c, rfl⟩
    exact ⟨a * c, b, by linear_combination hab⟩
  exact ⟨f.num, f.denom, hfd_ne, hcop_d1.mul_right hcop_d2, hcopM.mul_dvd hd_num1 hd_num2, hfn⟩

/-- Upgrading `ratCongrZero (Φ_n^4) f` + proper-divisor vanishing `ratCongrZero (Φ_d) f`
to `ratCongrZero ([n]_q * Φ_n^3) f`. -/
lemma ratCongrZero_qInt_mul_cyclotomic_cube {n : ℕ} (hn : 1 < n) {f : RatFunc ℚ}
    (h4 : ratCongrZero (cyclotomic n ℚ ^ 4) f)
    (hd : ∀ d ∈ n.divisors, 1 < d → d < n → ratCongrZero (cyclotomic d ℚ) f) :
    ratCongrZero (qInt (X : Polynomial ℚ) n * cyclotomic n ℚ ^ 3) f := by
  have hn0 : 0 < n := by omega
  rw [qInt_eq_prod_cyclotomic hn0]
  have hmem : n ∈ n.divisors.erase 1 :=
    mem_erase.mpr ⟨hn.ne', Nat.mem_divisors.mpr ⟨dvd_rfl, hn0.ne'⟩⟩
  rw [← mul_prod_erase (n.divisors.erase 1) (fun d => cyclotomic d ℚ) hmem]
  have hrew : cyclotomic n ℚ * (∏ x ∈ (n.divisors.erase 1).erase n, cyclotomic x ℚ) *
      cyclotomic n ℚ ^ 3 =
      (∏ x ∈ (n.divisors.erase 1).erase n, cyclotomic x ℚ) * cyclotomic n ℚ ^ 4 := by ring
  rw [hrew]
  have hcop_prod : IsCoprime (∏ x ∈ (n.divisors.erase 1).erase n, cyclotomic x ℚ)
      (cyclotomic n ℚ ^ 4) := by
    refine IsCoprime.prod_left fun d hdm => ?_
    have hne : d ≠ n := (mem_erase.mp hdm).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (mem_erase.mp (mem_erase.mp hdm).2).2
    exact (cyclotomic_isCoprime_of_ne hd_pos hn0 hne).pow_right
  refine ratCongrZero_mul hcop_prod ?_ h4
  set S := (n.divisors.erase 1).erase n
  have hS : ∀ d ∈ S, 0 < d ∧ 1 < d ∧ d < n ∧ d ∈ n.divisors := by
    intro d hdm
    have hne_n : d ≠ n := (mem_erase.mp hdm).1
    have hne_1 : d ≠ 1 := (mem_erase.mp (mem_erase.mp hdm).2).1
    have hd_mem : d ∈ n.divisors := (mem_erase.mp (mem_erase.mp hdm).2).2
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hd_le : d ≤ n := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd_mem)
    exact ⟨hd_pos, by omega, by omega, hd_mem⟩
  clear hrew hcop_prod
  clear_value S
  induction S using Finset.induction with
  | empty =>
    rw [prod_empty]
    exact ⟨f.num, f.denom, RatFunc.denom_ne_zero f, isCoprime_one_right, one_dvd _,
      (RatFunc.num_div_denom f).symm⟩
  | insert a s ha ih =>
    rw [prod_insert ha]
    have ha_info := hS a (mem_insert_self a s)
    have hcop_a : IsCoprime (cyclotomic a ℚ) (∏ x ∈ s, cyclotomic x ℚ) := by
      refine IsCoprime.prod_right fun d hds => ?_
      have hd_info := hS d (mem_insert_of_mem hds)
      exact cyclotomic_isCoprime_of_ne ha_info.1 hd_info.1 (fun h => ha (h ▸ hds))
    exact ratCongrZero_mul hcop_a
      (hd a ha_info.2.2.2 ha_info.2.1 ha_info.2.2.1)
      (ih fun d hds => hS d (mem_insert_of_mem hds))

/-- If `P ∈ ℚ[q]` vanishes at the primitive `d`-th root `exp(2πi/d)`, then `Φ_d(q) ∣ P`. -/
lemma cyclotomic_dvd_of_aeval_exp_eq_zero {d : ℕ} (hd : 0 < d) {P : Polynomial ℚ}
    (h0 : aeval (Complex.exp (2 * Real.pi * Complex.I / d)) P = 0) :
    cyclotomic d ℚ ∣ P := by
  have : NeZero (d : ℚ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d hd.ne'
  have hmin : minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / d)) = cyclotomic d ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hd)).symm
  rw [← hmin]
  exact minpoly.dvd ℚ _ h0

/-- Evaluation criterion for `ratCongrZero (cyclotomic d ℚ)`:
if `f = ∑_{i ∈ s} P_i / Q_i` where each `Q_i` is coprime to `Φ_d` and
`∑_{i ∈ s} aeval ζ (P_i) / aeval ζ (Q_i) = 0`, then `ratCongrZero (Φ_d) f`. -/
lemma ratCongrZero_cyclotomic_of_sum_aeval_zero {ι : Type*} {d : ℕ} (hd : 0 < d)
    (s : Finset ι) (P Q : ι → Polynomial ℚ)
    (hQ_ne : ∀ i ∈ s, Q i ≠ 0)
    (hQ_cop : ∀ i ∈ s, IsCoprime (Q i) (cyclotomic d ℚ))
    (hsum : ∑ i ∈ s, aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (P i) /
      aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (Q i) = 0) :
    ratCongrZero (cyclotomic d ℚ)
      (∑ i ∈ s, algebraMap (Polynomial ℚ) (RatFunc ℚ) (P i) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q i)) := by
  classical
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hQ_aeval_ne : ∀ i ∈ s, aeval ζ (Q i) ≠ 0 := by
    intro i hi hz
    have hdvd : cyclotomic d ℚ ∣ Q i := cyclotomic_dvd_of_aeval_exp_eq_zero hd hz
    have hunit : IsUnit (cyclotomic d ℚ) := (hQ_cop i hi).symm.isUnit_of_dvd' dvd_rfl hdvd
    exact (cyclotomic.irreducible_rat hd).not_isUnit hunit
  -- Common denominator `D = ∏ i ∈ s, Q i`
  set D : Polynomial ℚ := ∏ i ∈ s, Q i
  have hD_ne : D ≠ 0 := prod_ne_zero_iff.mpr hQ_ne
  have hD_cop : IsCoprime D (cyclotomic d ℚ) := IsCoprime.prod_left hQ_cop
  set N : Polynomial ℚ := ∑ i ∈ s, P i * ∏ j ∈ s.erase i, Q j
  refine ⟨N, D, hD_ne, hD_cop, ?_, ?_⟩
  · -- Show `aeval ζ N = 0`
    refine cyclotomic_dvd_of_aeval_exp_eq_zero hd ?_
    have hD_z : aeval ζ D ≠ 0 := by
      simp only [D, map_prod]
      exact prod_ne_zero_iff.mpr hQ_aeval_ne
    have hN_eq : aeval ζ N = aeval ζ D * ∑ i ∈ s, aeval ζ (P i) / aeval ζ (Q i) := by
      rw [mul_sum]
      simp only [N, D, map_sum, map_mul, map_prod]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_prod_erase s (fun j => aeval ζ (Q j)) hi]
      have hQi := hQ_aeval_ne i hi
      field_simp [hQi]
    rw [hN_eq, hsum, mul_zero]
  · -- Show `∑ P i / Q i = N / D` in `RatFunc ℚ`
    have hD_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD_ne
    rw [eq_div_iff hD_rf, sum_mul]
    simp only [N, D, map_sum, map_mul, map_prod]
    refine sum_congr rfl fun i hi => ?_
    have hQi : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hQ_ne i hi)
    rw [← mul_prod_erase s (fun j => algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q j)) hi]
    field_simp [hQi]

end RatCongruence

section MainSeriesDefs

/-- The left-hand side `L_n(q)` of Guo–Wang Conjecture 1 in `RatFunc ℚ`. -/
noncomputable def L_rat (n : ℕ) : RatFunc ℚ :=
  let q : RatFunc ℚ := RatFunc.X
  ∑ k ∈ range n, (-1) ^ k * qInt q (6 * k + 1) *
    (qPoch q (q ^ 2) k) ^ 3 / (qPoch (q ^ 4) (q ^ 4) k) ^ 3 * q ^ (3 * k * k)

/-- The right-hand side `R_n(q)` of Guo–Wang Conjecture 1 in `RatFunc ℚ`. -/
noncomputable def R_rat (n : ℕ) : RatFunc ℚ :=
  let q : RatFunc ℚ := RatFunc.X
  ∑ k ∈ range n, (-1) ^ k * qInt q (8 * k + 1) *
    (qPoch q (q ^ 4) k) ^ 3 / (qPoch (q ^ 4) (q ^ 4) k) ^ 3 * q ^ (2 * k * k + k)

end MainSeriesDefs

section ProperDivisorVanishing

/-- Cutoff index `cR d` for `R_n` modulo `Φ_d(q)` when `d` is odd:
`(d - 1) / 4` if `d ≡ 1 (mod 4)` and `(3 * d - 1) / 4` if `d ≡ 3 (mod 4)`. -/
def cR (d : ℕ) : ℕ :=
  if d % 4 = 1 then (d - 1) / 4 else (3 * d - 1) / 4

lemma four_mul_cR_add_one {d : ℕ} (hd_odd : d % 2 = 1) :
    4 * cR d + 1 = if d % 4 = 1 then d else 3 * d := by
  unfold cR
  split_ifs with h <;> omega

lemma cR_lt {d : ℕ} (hd1 : 1 < d) (hd_odd : d % 2 = 1) : cR d < d := by
  unfold cR
  split_ifs <;> omega

/-- `1 - X^m` is coprime to `Φ_d(q)` whenever `¬ (d ∣ m)`. -/
lemma one_sub_X_pow_isCoprime_cyclotomic {d m : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ m) :
    IsCoprime (1 - X ^ m : Polynomial ℚ) (cyclotomic d ℚ) := by
  have hirr : Irreducible (cyclotomic d ℚ) := cyclotomic.irreducible_rat hd
  rw [isCoprime_comm]
  refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have hroot : aeval ζ (cyclotomic d ℚ) = 0 := by
    have := (isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
    simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
  have hval : aeval ζ (1 - X ^ m : Polynomial ℚ) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, hroot, zero_mul]
  simp only [map_sub, map_one, map_pow, aeval_X] at hval
  exact hnd (hprim.dvd_of_pow_eq_one m (sub_eq_zero.mp hval).symm)

/-- `1 - X^(m*d) = (1 - X^d) * qInt (X^d) m` and `qInt (X^d) m` is coprime to `Φ_d(q)` for `m ≥ 1`. -/
lemma one_sub_X_pow_mul_eq (d m : ℕ) :
    (1 - X ^ (m * d) : Polynomial ℚ) = (1 - X ^ d) * qInt (X ^ d : Polynomial ℚ) m := by
  rw [mul_comm, pow_mul, one_sub_mul_qInt]

lemma qInt_X_pow_isCoprime_cyclotomic {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    IsCoprime (qInt (X ^ d : Polynomial ℚ) m) (cyclotomic d ℚ) := by
  have hirr : Irreducible (cyclotomic d ℚ) := cyclotomic.irreducible_rat hd
  rw [isCoprime_comm]
  refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have hroot : aeval ζ (cyclotomic d ℚ) = 0 := by
    have := (isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
    simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
  have hval : aeval ζ (qInt (X ^ d : Polynomial ℚ) m) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, hroot, zero_mul]
  unfold qInt at hval
  simp only [map_sum, map_pow, aeval_X, hprim.pow_eq_one, one_pow, sum_const,
    card_range, nsmul_eq_mul, mul_one] at hval
  exact Nat.cast_ne_zero.mpr hm.ne' hval

/-- `cyclotomic d ℚ ∣ 1 - X ^ d` for `d > 0`. -/
lemma cyclotomic_dvd_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    cyclotomic d ℚ ∣ (1 - X ^ d : Polynomial ℚ) := by
  have h1 : cyclotomic d ℚ ∣ X ^ d - 1 := cyclotomic.dvd_X_pow_sub_one d ℚ
  have : (1 - X ^ d : Polynomial ℚ) = -(X ^ d - 1) := by ring
  rw [this]
  exact dvd_neg.mpr h1

/-- Evaluation of `qPoch (X^4) (X^4) (b * d + i)` factored by `(1 - X^d)^b`. -/
lemma qPoch_X4_block_factor {d : ℕ} (hd : 1 < d) (hd_odd : d % 2 = 1) (b i : ℕ) (hi : i < d) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ IsCoprime Q (cyclotomic d ℚ) ∧
      qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (b * d + i) = (1 - X ^ d) ^ b * Q ∧
      aeval (Complex.exp (2 * Real.pi * Complex.I / d)) Q =
        (∏ a ∈ range b, (4 * (a + 1) : ℂ) *
          qPoch ((Complex.exp (2 * Real.pi * Complex.I / d)) ^ 4)
            ((Complex.exp (2 * Real.pi * Complex.I / d)) ^ 4) (d - 1)) *
        qPoch ((Complex.exp (2 * Real.pi * Complex.I / d)) ^ 4)
          ((Complex.exp (2 * Real.pi * Complex.I / d)) ^ 4) i := by
  have hd0 : 0 < d := by omega
  have hcop4 : Nat.Coprime 4 d := by
    have : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd_odd)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using this.pow_left 2
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0.ne'
  induction b with
  | zero =>
    refine ⟨qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) i, ?_, ?_, by simp, ?_⟩
    · have hcop := qPoch_X4_isCoprime_cyclotomic hd0 hcop4 hi
      intro hz
      rw [hz] at hcop
      exact (cyclotomic.irreducible_rat hd0).not_isUnit (isCoprime_zero_left.mp hcop)
    · exact qPoch_X4_isCoprime_cyclotomic hd0 hcop4 hi
    · simp [qPoch]
  | succ b ih =>
    rcases ih with ⟨Q, hQ_ne, hQ_cop, hQ_eq, hQ_eval⟩
    -- `(X^4; X^4)_{(b+1)*d + i} = (X^4; X^4)_{b*d} * (X^{4*b*d + 4}; X^4)_d * ...`
    -- Easier: split `(b+1)*d + i = (b*d + i) + d`? Better: split `(b+1)*d + i = b*d + (d + i)`!
    -- Even easier: split at `b*d` vs `(b+1)*d`:
    -- `qPoch (X^4) (X^4) ((b+1)*d + i) = qPoch (X^4) (X^4) (b*d + i) * ...`? No, indices shift by `d`!
    -- Split `qPoch (X^4) (X^4) ((b+1)*d + i) = qPoch (X^4) (X^4) (b*d) * qPoch (X^(4*(b*d+1))) (X^4) d * qPoch (X^(4*((b+1)*d+1))) (X^4) i`!
    -- Actually, we can just factor `qPoch (X^4) (X^4) ((b+1)*d + i)` directly from `qPoch_add`:
    have hadd : (b + 1) * d + i = (b * d + i) + d := by ring
    rw [hadd, qPoch_add, hQ_eq]
    set j0 := d - 1 - i
    have hj0_mem : j0 ∈ range d := mem_range.mpr (by omega)
    have hprod_split : qPoch ((X ^ 4 : Polynomial ℚ) * (X ^ 4) ^ (b * d + i)) (X ^ 4) d =
        (1 - X ^ (4 * (b + 1) * d)) *
        ∏ j ∈ (range d).erase j0, (1 - (X ^ 4 : Polynomial ℚ) * (X ^ 4) ^ (b * d + i) * (X ^ 4) ^ j) := by
      unfold qPoch
      rw [← mul_prod_erase (range d) _ hj0_mem]
      congr 1
      have hexp : 4 + 4 * (b * d + i) + 4 * j0 = 4 * (b + 1) * d := by
        dsimp only [j0]; zify [show 1 ≤ d by omega, show i ≤ d - 1 by omega]; ring
      have hpow : (X ^ 4 : Polynomial ℚ) * (X ^ 4) ^ (b * d + i) * (X ^ 4) ^ j0 =
          X ^ (4 + 4 * (b * d + i) + 4 * j0) := by ring
      rw [hpow, hexp]
    rw [hprod_split, one_sub_X_pow_mul_eq d (4 * (b + 1))]
    set R : Polynomial ℚ := ∏ j ∈ (range d).erase j0,
      (1 - (X ^ 4 : Polynomial ℚ) * (X ^ 4) ^ (b * d + i) * (X ^ 4) ^ j)
    refine ⟨Q * (qInt (X ^ d : Polynomial ℚ) (4 * (b + 1)) * R), ?_, ?_, ?_, ?_⟩
    · have hcop_qint := qInt_X_pow_isCoprime_cyclotomic hd0 (show 0 < 4 * (b + 1) by omega)
      have hcop_R : IsCoprime R (cyclotomic d ℚ) := by
        refine IsCoprime.prod_left fun j hj => ?_
        have hne : j ≠ j0 := (mem_erase.mp hj).1
        have hlt : j < d := mem_range.mp (mem_erase.mp hj).2
        have hpow : (X ^ 4 : Polynomial ℚ) * (X ^ 4) ^ (b * d + i) * (X ^ 4) ^ j =
            X ^ (4 * (b * d + i + 1 + j)) := by ring
        rw [hpow]
        refine one_sub_X_pow_isCoprime_cyclotomic hd0 fun hdvd => ?_
        have hdvd' : d ∣ b * d + i + 1 + j := hcop4.symm.dvd_of_dvd_mul_left hdvd
        have hdvd'' : d ∣ i + 1 + j := by
          have : b * d + i + 1 + j = b * d + (i + 1 + j) := by ring
          rw [this] at hdvd'
          exact (Nat.dvd_add_right (dvd_mul_left d b)).mp hdvd'
        rcases hdvd'' with ⟨t, ht⟩
        have ht1 : t = 1 := by nlinarith
        subst ht1; dsimp only [j0] at hne; omega
      have hcop_all : IsCoprime (qInt (X ^ d : Polynomial ℚ) (4 * (b + 1)) * R) (cyclotomic d ℚ) :=
        hcop_qint.mul_left hcop_R
      intro hz
      have h0 : qInt (X ^ d : Polynomial ℚ) (4 * (b + 1)) * R = 0 :=
        (mul_eq_zero.mp hz).resolve_left hQ_ne
      rw [h0] at hcop_all
      exact (cyclotomic.irreducible_rat hd0).not_isUnit (isCoprime_zero_left.mp hcop_all)
    · refine hQ_cop.mul_left ((qInt_X_pow_isCoprime_cyclotomic hd0 (by omega)).mul_left ?_)
      refine IsCoprime.prod_left fun j hj => ?_
      have hne : j ≠ j0 := (mem_erase.mp hj).1
      have hlt : j < d := mem_range.mp (mem_erase.mp hj).2
      have hpow : (X ^ 4 : Polynomial ℚ) * (X ^ 4) ^ (b * d + i) * (X ^ 4) ^ j =
          X ^ (4 * (b * d + i + 1 + j)) := by ring
      rw [hpow]
      refine one_sub_X_pow_isCoprime_cyclotomic hd0 fun hdvd => ?_
      have hdvd' : d ∣ b * d + i + 1 + j := hcop4.symm.dvd_of_dvd_mul_left hdvd
      have hdvd'' : d ∣ i + 1 + j := by
        have : b * d + i + 1 + j = b * d + (i + 1 + j) := by ring
        rw [this] at hdvd'
        exact (Nat.dvd_add_right (dvd_mul_left d b)).mp hdvd'
      rcases hdvd'' with ⟨t, ht⟩
      have ht1 : t = 1 := by nlinarith
      subst ht1; dsimp only [j0] at hne; omega
    · rw [pow_succ]; ring
    · simp only [map_mul, hQ_eval, prod_range_succ]
      have hqint_eval : aeval ζ (qInt (X ^ d : Polynomial ℚ) (4 * (b + 1))) = (4 * (b + 1) : ℂ) := by
        unfold qInt
        simp only [map_sum, map_pow, aeval_X, hprim.pow_eq_one, one_pow, sum_const,
          card_range, nsmul_eq_mul, mul_one]
        push_cast; ring
      have hR_eval : aeval ζ R = qPoch (ζ ^ 4) (ζ ^ 4) (d - 1) := by
        simp only [R, map_prod, map_sub, map_one, map_mul, map_pow, aeval_X]
        -- Bijection between `(range d).erase j0` and `range (d - 1)` via `j ↦ (i + j) % d`!
        unfold qPoch
        refine Finset.prod_bij (fun j _ => (i + j) % d) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : j ≠ j0 := (mem_erase.mp hj).1
          have hlt : j < d := mem_range.mp (mem_erase.mp hj).2
          rw [mem_range]
          have hmod_ne : (i + j) % d ≠ d - 1 := by
            intro heq
            by_cases hsum : i + j < d
            · rw [Nat.mod_eq_of_lt hsum] at heq; omega
            · have hsub : (i + j) % d = i + j - d := by
                have h2 : i + j < d + d := by omega
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at heq; omega
          have hmod_lt : (i + j) % d < d := Nat.mod_lt _ hd0
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have hlt₁ : j₁ < d := mem_range.mp (mem_erase.mp hj₁).2
          have hlt₂ : j₂ < d := mem_range.mp (mem_erase.mp hj₂).2
          by_cases h1 : i + j₁ < d <;> by_cases h2 : i + j₂ < d
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        · intro k hk
          rw [mem_range] at hk
          refine ⟨(k + d - i) % d, ?_, ?_⟩
          · rw [mem_erase, mem_range]
            refine ⟨?_, Nat.mod_lt _ hd0⟩
            intro heq
            by_cases hki : i ≤ k
            · have : (k + d - i) % d = k - i := by
                rw [show k + d - i = (k - i) + d by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this] at heq; omega
            · have : (k + d - i) % d = k + d - i := Nat.mod_eq_of_lt (by omega)
              rw [this] at heq; omega
          · by_cases hki : i ≤ k
            · have h1 : (k + d - i) % d = k - i := by
                rw [show k + d - i = (k - i) + d by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [h1, show i + (k - i) = k by omega, Nat.mod_eq_of_lt (by omega)]
            · have h1 : (k + d - i) % d = k + d - i := Nat.mod_eq_of_lt (by omega)
              rw [h1, show i + (k + d - i) = k + d by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
        · intro j _
          congr 1
          have hpow1 : ζ ^ 4 * (ζ ^ 4) ^ (b * d + i) * (ζ ^ 4) ^ j =
              ζ ^ 4 * ((ζ ^ d) ^ b) ^ 4 * (ζ ^ (i + j)) ^ 4 := by ring
          have hpow2 : ζ ^ 4 * (ζ ^ 4) ^ ((i + j) % d) = ζ ^ 4 * (ζ ^ ((i + j) % d)) ^ 4 := by ring
          rw [hpow1, hpow2, hprim.pow_eq_one, one_pow, one_pow, mul_one]
          congr 2
          conv_lhs => rw [← Nat.div_add_mod (i + j) d]
          rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
      rw [hqint_eval, hR_eval]
      ring

/-- Inner sum vanishing for `R` at a primitive `d`-th root of unity `ζ` (for any odd `d > 1`). -/
lemma R_inner_sum_zero {d : ℕ} (hd : 1 < d) (hd_odd : d % 2 = 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    ∑ i ∈ range (cR d + 1),
      (-1 : ℂ) ^ i * qInt ζ (8 * i + 1) * (qPoch ζ (ζ ^ 4) i) ^ 3 /
        (qPoch (ζ ^ 4) (ζ ^ 4) i) ^ 3 * ζ ^ (2 * i * i + i) = 0 := by
  intro ζ
  have hd0 : 0 < d := by omega
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0.ne'
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hd0.ne'
  have hζ1 : 1 - ζ ≠ 0 := by
    intro hz
    have h1 : ζ = 1 := (sub_eq_zero.mp hz).symm
    have hord := hprim.eq_orderOf
    rw [h1, orderOf_one] at hord
    omega
  have hcop4 : Nat.Coprime 4 d := by
    have : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd_odd)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using this.pow_left 2
  set c := cR d
  have hc_lt : c < d := cR_lt hd hd_odd
  have h4c1 : ζ ^ (4 * c + 1) = 1 := by
    have h4 := four_mul_cR_add_one hd_odd
    change 4 * c + 1 = _ at h4
    split_ifs at h4 with hmod
    · rw [h4, hprim.pow_eq_one]
    · rw [h4, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  -- Define summand `f i` and prove `f i + f (c - i) = 0` for all `i ≤ c`!
  set f : ℕ → ℂ := fun i =>
    (-1 : ℂ) ^ i * qInt ζ (8 * i + 1) * (qPoch ζ (ζ ^ 4) i) ^ 3 /
      (qPoch (ζ ^ 4) (ζ ^ 4) i) ^ 3 * ζ ^ (2 * i * i + i)
  have hpair : ∀ i ≤ c, f i + f (c - i) = 0 := by
    intro i hi
    -- Key identity: `qPoch ζ (ζ^4) (c - i) / qPoch (ζ^4) (ζ^4) (c - i) = ...`
    -- Even cleaner: both `qPoch ζ (ζ^4) c` and `qPoch (ζ^4) (ζ^4) c` are nonzero and related by `qPoch_reverse`!
    have hP_ne : ∀ k ≤ c, qPoch (ζ ^ 4) (ζ ^ 4) k ≠ 0 := by
      intro k hk
      unfold qPoch
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      rw [mem_range] at hj
      intro hz
      have hpow : ζ ^ (4 * (j + 1)) = 1 := by
        have := (sub_eq_zero.mp hz).symm
        calc ζ ^ (4 * (j + 1)) = ζ ^ 4 * (ζ ^ 4) ^ j := by ring
          _ = 1 := this
      have hnd := hcop4.symm.dvd_of_dvd_mul_left (hprim.dvd_of_pow_eq_one _ hpow)
      have := Nat.le_of_dvd (Nat.succ_pos j) hnd
      omega
    have hP1_ne : ∀ k ≤ c, qPoch ζ (ζ ^ 4) k ≠ 0 := by
      intro k hk
      unfold qPoch
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      rw [mem_range] at hj
      intro hz
      have hpow : ζ ^ (4 * j + 1) = 1 := by
        have := (sub_eq_zero.mp hz).symm
        calc ζ ^ (4 * j + 1) = ζ * (ζ ^ 4) ^ j := by ring
          _ = 1 := this
      have hdvd := hprim.dvd_of_pow_eq_one _ hpow
      have h4 := four_mul_cR_add_one hd_odd
      change 4 * c + 1 = _ at h4
      have hdvd' : d ∣ 4 * (c - j) := by
        have hdiff : 4 * (c - j) + (4 * j + 1) = 4 * c + 1 := by omega
        have hd_4c1 : d ∣ 4 * c + 1 := by
          split_ifs at h4 <;> [exact ⟨1, by omega⟩; exact ⟨3, by omega⟩]
        exact (Nat.dvd_add_left hdvd).mp (hdiff ▸ hd_4c1)
      have hnd := hcop4.symm.dvd_of_dvd_mul_left hdvd'
      have := Nat.le_of_dvd (by omega) hnd
      omega
    -- Relate `qPoch ζ (ζ^4) (c - i) / qPoch (ζ^4) (ζ^4) (c - i)` to `qPoch ζ (ζ^4) i / qPoch (ζ^4) (ζ^4) i`:
    -- By splitting `qPoch ζ (ζ^4) c = qPoch ζ (ζ^4) (c - i) * qPoch (ζ^(4*(c-i)+1)) (ζ^4) i`
    -- and reversing the second factor using `ζ^(4c+1) = 1`:
    have hsplit_num : qPoch ζ (ζ ^ 4) c =
        qPoch ζ (ζ ^ 4) (c - i) * qPoch (ζ * (ζ ^ 4) ^ (c - i)) (ζ ^ 4) i := by
      rw [← qPoch_add, Nat.sub_add_cancel hi]
    have hsplit_den : qPoch (ζ ^ 4) (ζ ^ 4) c =
        qPoch (ζ ^ 4) (ζ ^ 4) (c - i) * qPoch (ζ ^ 4 * (ζ ^ 4) ^ (c - i)) (ζ ^ 4) i := by
      rw [← qPoch_add, Nat.sub_add_cancel hi]
    have hrev_num : qPoch (ζ * (ζ ^ 4) ^ (c - i)) (ζ ^ 4) i =
        (-(ζ * (ζ ^ 4) ^ (c - i))) ^ i * (ζ ^ 4) ^ (i * (i - 1) / 2) * qPoch (ζ ^ 4) (ζ ^ 4) i := by
      rw [qPoch_reverse (mul_ne_zero hζ_ne (pow_ne_zero _ (pow_ne_zero _ hζ_ne)))
        (pow_ne_zero 4 hζ_ne) i]
      congr 2
      -- `(ζ * (ζ^4)^(c-i))⁻¹ * (ζ^4)^(1 - i) = ζ^4` because `ζ^(4c+1) = 1`!
      have h1 : (ζ * (ζ ^ 4) ^ (c - i)) * ((ζ ^ 4) ^ (1 - (i : ℤ)))⁻¹ * ζ ^ 4 = 1 := by
        rw [← zpow_neg, neg_sub]
        have heq : ζ ^ (1 : ℤ) * ζ ^ (4 * ((c - i : ℕ) : ℤ)) * ζ ^ (4 * ((i : ℤ) - 1)) * ζ ^ (4 : ℤ) =
            ζ ^ ((4 * c + 1 : ℕ) : ℤ) := by
          rw [← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne]
          congr 1; push_cast [hi]; ring
        rw [zpow_natCast, h4c1] at heq
        have hconv : (ζ * (ζ ^ 4) ^ (c - i)) * (ζ ^ 4) ^ ((i : ℤ) - 1) * ζ ^ 4 =
            ζ ^ (1 : ℤ) * ζ ^ (4 * ((c - i : ℕ) : ℤ)) * ζ ^ (4 * ((i : ℤ) - 1)) * ζ ^ (4 : ℤ) := by
          rw [← zpow_natCast (ζ ^ 4) (c - i), ← zpow_natCast ζ 4, ← zpow_mul, ← zpow_mul]
          simp [zpow_one, zpow_natCast]
        exact hconv.trans heq
      have h2 : (ζ * (ζ ^ 4) ^ (c - i))⁻¹ * (ζ ^ 4) ^ (1 - (i : ℤ)) = ζ ^ 4 := by
        have hnz1 : ζ * (ζ ^ 4) ^ (c - i) ≠ 0 :=
          mul_ne_zero hζ_ne (pow_ne_zero _ (pow_ne_zero _ hζ_ne))
        have hnz2 : (ζ ^ 4) ^ (1 - (i : ℤ)) ≠ 0 := zpow_ne_zero _ (pow_ne_zero 4 hζ_ne)
        apply mul_left_cancel₀ hnz1
        rw [← mul_assoc, mul_inv_cancel₀ hnz1, one_mul]
        apply mul_right_cancel₀ (inv_ne_zero hnz2)
        rw [mul_inv_cancel₀ hnz2]
        have : ζ * (ζ ^ 4) ^ (c - i) * ζ ^ 4 * ((ζ ^ 4) ^ (1 - (i : ℤ)))⁻¹ =
            ζ * (ζ ^ 4) ^ (c - i) * ((ζ ^ 4) ^ (1 - (i : ℤ)))⁻¹ * ζ ^ 4 := by ring
        rw [this, h1]
      exact h2
    have hrev_den : qPoch (ζ ^ 4 * (ζ ^ 4) ^ (c - i)) (ζ ^ 4) i =
        (-(ζ ^ 4 * (ζ ^ 4) ^ (c - i))) ^ i * (ζ ^ 4) ^ (i * (i - 1) / 2) * qPoch ζ (ζ ^ 4) i := by
      rw [qPoch_reverse (mul_ne_zero (pow_ne_zero 4 hζ_ne) (pow_ne_zero _ (pow_ne_zero _ hζ_ne)))
        (pow_ne_zero 4 hζ_ne) i]
      congr 2
      have h1 : (ζ ^ 4 * (ζ ^ 4) ^ (c - i)) * ((ζ ^ 4) ^ (1 - (i : ℤ)))⁻¹ * ζ = 1 := by
        rw [← zpow_neg, neg_sub]
        have heq : ζ ^ (4 : ℤ) * ζ ^ (4 * ((c - i : ℕ) : ℤ)) * ζ ^ (4 * ((i : ℤ) - 1)) * ζ ^ (1 : ℤ) =
            ζ ^ ((4 * c + 1 : ℕ) : ℤ) := by
          rw [← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne]
          congr 1; push_cast [hi]; ring
        rw [zpow_natCast, h4c1] at heq
        have hconv : (ζ ^ 4 * (ζ ^ 4) ^ (c - i)) * (ζ ^ 4) ^ ((i : ℤ) - 1) * ζ =
            ζ ^ (4 : ℤ) * ζ ^ (4 * ((c - i : ℕ) : ℤ)) * ζ ^ (4 * ((i : ℤ) - 1)) * ζ ^ (1 : ℤ) := by
          rw [← zpow_natCast (ζ ^ 4) (c - i), ← zpow_natCast ζ 4, ← zpow_mul, ← zpow_mul]
          simp [zpow_one, zpow_natCast]
        exact hconv.trans heq
      have hnz1 : ζ ^ 4 * (ζ ^ 4) ^ (c - i) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 4 hζ_ne) (pow_ne_zero _ (pow_ne_zero _ hζ_ne))
      have hnz2 : (ζ ^ 4) ^ (1 - (i : ℤ)) ≠ 0 := zpow_ne_zero _ (pow_ne_zero 4 hζ_ne)
      apply mul_left_cancel₀ hnz1
      rw [← mul_assoc, mul_inv_cancel₀ hnz1, one_mul]
      apply mul_right_cancel₀ (inv_ne_zero hnz2)
      rw [mul_inv_cancel₀ hnz2]
      have : ζ ^ 4 * (ζ ^ 4) ^ (c - i) * ζ * ((ζ ^ 4) ^ (1 - (i : ℤ)))⁻¹ =
          ζ ^ 4 * (ζ ^ 4) ^ (c - i) * ((ζ ^ 4) ^ (1 - (i : ℤ)))⁻¹ * ζ := by ring
      rw [this, h1]
    -- Also `qPoch ζ (ζ^4) c / qPoch (ζ^4) (ζ^4) c = (-1)^c * ζ^(c*(2*c+1))` (from `hrev_num` at `i = c`)!
    -- Even simpler: take `i = c` in `hrev_num` and `hrev_den`!
    -- Wait: from `hsplit_num, hsplit_den, hrev_num, hrev_den`:
    -- `(qPoch ζ (ζ^4) (c-i) / qPoch (ζ^4) (ζ^4) (c-i)) = (qPoch ζ (ζ^4) c / qPoch (ζ^4) (ζ^4) c) * (ζ^3)^i * (qPoch ζ (ζ^4) i / qPoch (ζ^4) (ζ^4) i)`!
    -- Wait: at `i = 0`, `qPoch ζ (ζ^4) c / qPoch (ζ^4) (ζ^4) c` ALSO equals `(-1)^c * ζ^...` by `qPoch_reverse` at `k = c`:
    have hc_ratio : qPoch ζ (ζ ^ 4) c = (-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * qPoch (ζ ^ 4) (ζ ^ 4) c := by
      have := hrev_num
      -- Do `qPoch_reverse` directly at `k = c`:
      rw [qPoch_reverse hζ_ne (pow_ne_zero 4 hζ_ne) c]
      congr 2
      have h1 : ζ * ((ζ ^ 4) ^ (1 - (c : ℤ)))⁻¹ * ζ ^ 4 = 1 := by
        rw [← zpow_neg, neg_sub]
        have heq : ζ ^ (1 : ℤ) * ζ ^ (4 * ((c : ℤ) - 1)) * ζ ^ (4 : ℤ) = ζ ^ ((4 * c + 1 : ℕ) : ℤ) := by
          rw [← zpow_add₀ hζ_ne, ← zpow_add₀ hζ_ne]; congr 1; push_cast; ring
        rw [zpow_natCast, h4c1] at heq
        have hconv : ζ * (ζ ^ 4) ^ ((c : ℤ) - 1) * ζ ^ 4 =
            ζ ^ (1 : ℤ) * ζ ^ (4 * ((c : ℤ) - 1)) * ζ ^ (4 : ℤ) := by
          rw [← zpow_natCast ζ 4, ← zpow_mul]
          simp [zpow_one, zpow_natCast]
        exact hconv.trans heq
      have hnz2 : (ζ ^ 4) ^ (1 - (c : ℤ)) ≠ 0 := zpow_ne_zero _ (pow_ne_zero 4 hζ_ne)
      apply mul_left_cancel₀ hζ_ne
      rw [← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
      apply mul_right_cancel₀ (inv_ne_zero hnz2)
      rw [mul_inv_cancel₀ hnz2]
      have : ζ * ζ ^ 4 * ((ζ ^ 4) ^ (1 - (c : ℤ)))⁻¹ = ζ * ((ζ ^ 4) ^ (1 - (c : ℤ)))⁻¹ * ζ ^ 4 := by ring
      rw [this, h1]
    -- Combine `hsplit_num, hsplit_den, hrev_num, hrev_den, hc_ratio`:
    have hratio : qPoch ζ (ζ ^ 4) (c - i) / qPoch (ζ ^ 4) (ζ ^ 4) (c - i) =
        (-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i *
          (qPoch ζ (ζ ^ 4) i / qPoch (ζ ^ 4) (ζ ^ 4) i) := by
      have hd_ci := hP_ne (c - i) (Nat.sub_le c i)
      have hd_i := hP_ne i hi
      have hd_c := hP_ne c le_rfl
      have hnum_eq : qPoch ζ (ζ ^ 4) (c - i) *
          ((-(ζ * (ζ ^ 4) ^ (c - i))) ^ i * (ζ ^ 4) ^ (i * (i - 1) / 2) * qPoch (ζ ^ 4) (ζ ^ 4) i) =
          (-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) *
          (qPoch (ζ ^ 4) (ζ ^ 4) (c - i) *
            ((-(ζ ^ 4 * (ζ ^ 4) ^ (c - i))) ^ i * (ζ ^ 4) ^ (i * (i - 1) / 2) * qPoch ζ (ζ ^ 4) i)) := by
        rw [← hrev_num, ← hsplit_num, ← hrev_den, ← hsplit_den, hc_ratio]
      have hfac_ne : (-(ζ * (ζ ^ 4) ^ (c - i))) ^ i * (ζ ^ 4) ^ (i * (i - 1) / 2) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero hζ_ne (pow_ne_zero _ (pow_ne_zero _ hζ_ne)))))
          (pow_ne_zero _ (pow_ne_zero 4 hζ_ne))
      have hpow3 : (-(ζ ^ 4 * (ζ ^ 4) ^ (c - i))) ^ i = (ζ ^ 3) ^ i * (-(ζ * (ζ ^ 4) ^ (c - i))) ^ i := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow3] at hnum_eq
      have hnum_eq' : qPoch ζ (ζ ^ 4) (c - i) * qPoch (ζ ^ 4) (ζ ^ 4) i =
          (-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i *
            (qPoch (ζ ^ 4) (ζ ^ 4) (c - i) * qPoch ζ (ζ ^ 4) i) := by
        apply mul_right_cancel₀ hfac_ne
        linear_combination hnum_eq
      rw [div_eq_iff hd_ci]
      apply mul_right_cancel₀ hd_i
      calc qPoch ζ (ζ ^ 4) (c - i) * qPoch (ζ ^ 4) (ζ ^ 4) i
          = (-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i *
              (qPoch (ζ ^ 4) (ζ ^ 4) (c - i) * qPoch ζ (ζ ^ 4) i) := hnum_eq'
        _ = (-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i *
              (qPoch ζ (ζ ^ 4) i / qPoch (ζ ^ 4) (ζ ^ 4) i) *
              qPoch (ζ ^ 4) (ζ ^ 4) (c - i) * qPoch (ζ ^ 4) (ζ ^ 4) i := by
            field_simp [hd_i]
    -- Also relate `qInt ζ (8 * (c - i) + 1)` to `qInt ζ (8 * i + 1)`:
    have hqint : qInt ζ (8 * (c - i) + 1) = -ζ ^ (8 * (c - i) + 1) * qInt ζ (8 * i + 1) := by
      apply mul_right_cancel₀ hζ1
      rw [qInt_mul_one_sub, mul_assoc, qInt_mul_one_sub]
      have hexp : ζ ^ (8 * (c - i) + 1) * ζ ^ (8 * i + 1) = 1 := by
        rw [← pow_add, show (8 * (c - i) + 1) + (8 * i + 1) = 2 * (4 * c + 1) by omega,
          mul_comm, pow_mul, h4c1, one_pow]
      linear_combination -hexp
    -- Now assemble `f (c - i)` and show `f i + f (c - i) = 0`!
    dsimp only [f]
    rw [mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow, hratio, hqint]
    -- Simplify the scalar coefficient:
    -- `(-1)^(c-i) * (-ζ^(8(c-i)+1)) * ((-ζ)^c * (ζ^4)^(c(c-1)/2) * (ζ^3)^i)^3 * ζ^(2(c-i)^2+(c-i)) = - (-1)^i * ζ^(2i^2+i)`
    have hcoeff : (-1 : ℂ) ^ (c - i) * -ζ ^ (8 * (c - i) + 1) *
        ((-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i) ^ 3 *
        ζ ^ (2 * (c - i) * (c - i) + (c - i)) =
        -((-1 : ℂ) ^ i * ζ ^ (2 * i * i + i)) := by
      have hsign : (-1 : ℂ) ^ (c - i) * ((-1 : ℂ) ^ c) ^ 3 = (-1 : ℂ) ^ i := by
        have h1 : ((-1 : ℂ) ^ c) ^ 3 = (-1 : ℂ) ^ c := by
          rw [← pow_mul, show c * 3 = c + 2 * c by ring, pow_add, pow_mul]
          norm_num
        rw [h1, ← pow_add, show (c - i) + c = i + 2 * (c - i) by omega, pow_add, pow_mul]
        norm_num
      have hneg_pow : (-ζ) ^ c = (-1 : ℂ) ^ c * ζ ^ c := by rw [← mul_pow, neg_one_mul]
      rw [hneg_pow]
      have htri2 : 4 * (c * (c - 1) / 2) = 2 * c * (c - 1) := by
        rcases (Nat.even_mul_pred_self c).two_dvd with ⟨m, hm⟩
        rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]
        linarith
      have hpow_z : ζ ^ (8 * (c - i) + 1) * (ζ ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i) ^ 3 *
          ζ ^ (2 * (c - i) * (c - i) + (c - i)) = ζ ^ (2 * i * i + i) := by
        -- Combine all powers of `ζ` into a single exponent and compare mod `4*c + 1`!
        have he1 : (ζ ^ 4) ^ (c * (c - 1) / 2) = ζ ^ (2 * c * (c - 1)) := by
          rw [← pow_mul, htri2]
        rw [he1]
        have hLHS_exp : ζ ^ (8 * (c - i) + 1) * (ζ ^ c * ζ ^ (2 * c * (c - 1)) * (ζ ^ 3) ^ i) ^ 3 *
            ζ ^ (2 * (c - i) * (c - i) + (c - i)) =
            ζ ^ ((8 * (c - i) + 1) + 3 * c + 6 * c * (c - 1) + 9 * i + (2 * (c - i) * (c - i) + (c - i))) := by
          ring
        rw [hLHS_exp]
        -- Show exponent = `(2 * i * i + i) + (4 * c + 1) * (2 * c - i + 1)` (Wait: check algebra!)
        -- Let's check: `6*c*(c-1) + 3*c + 2*(c-i)^2 + 9*(c-i) + 1 + 9*i`
        -- `= 6c^2 - 6c + 3c + 2c^2 - 4ci + 2i^2 + 9c - 9i + 1 + 9i = 8c^2 + 6c + 1 - 4ci + 2i^2`
        -- Subtract `(2i^2 + i)`: `= 8c^2 + 6c + 1 - 4ci - i = (4c + 1)(2c + 1 - i)`!!
        have hexp_eq : (8 * (c - i) + 1) + 3 * c + 6 * c * (c - 1) + 9 * i +
            (2 * (c - i) * (c - i) + (c - i)) =
            (2 * i * i + i) + (4 * c + 1) * (2 * c + 1 - i) := by
          by_cases hc0 : c = 0
          · have hi0 : i = 0 := by omega
            simp [hc0, hi0]
          · zify [hi, show i ≤ 2 * c + 1 by omega, show 1 ≤ c by omega]
            ring
        rw [hexp_eq, pow_add, pow_mul, h4c1, one_pow, mul_one]
      calc (-1 : ℂ) ^ (c - i) * -ζ ^ (8 * (c - i) + 1) *
            ((-1 : ℂ) ^ c * ζ ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i) ^ 3 *
            ζ ^ (2 * (c - i) * (c - i) + (c - i))
          = -(((-1 : ℂ) ^ (c - i) * ((-1 : ℂ) ^ c) ^ 3) *
              (ζ ^ (8 * (c - i) + 1) * (ζ ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i) ^ 3 *
                ζ ^ (2 * (c - i) * (c - i) + (c - i)))) := by ring
        _ = -((-1 : ℂ) ^ i * ζ ^ (2 * i * i + i)) := by rw [hsign, hpow_z]
    calc (-1 : ℂ) ^ i * qInt ζ (8 * i + 1) *
          (qPoch ζ (ζ ^ 4) i / qPoch (ζ ^ 4) (ζ ^ 4) i) ^ 3 * ζ ^ (2 * i * i + i) +
        (-1 : ℂ) ^ (c - i) * (-ζ ^ (8 * (c - i) + 1) * qInt ζ (8 * i + 1)) *
          ((-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i *
            (qPoch ζ (ζ ^ 4) i / qPoch (ζ ^ 4) (ζ ^ 4) i)) ^ 3 *
          ζ ^ (2 * (c - i) * (c - i) + (c - i))
        = ((-1 : ℂ) ^ i * ζ ^ (2 * i * i + i) +
            (-1 : ℂ) ^ (c - i) * -ζ ^ (8 * (c - i) + 1) *
              ((-ζ) ^ c * (ζ ^ 4) ^ (c * (c - 1) / 2) * (ζ ^ 3) ^ i) ^ 3 *
              ζ ^ (2 * (c - i) * (c - i) + (c - i))) *
          (qInt ζ (8 * i + 1) * (qPoch ζ (ζ ^ 4) i / qPoch (ζ ^ 4) (ζ ^ 4) i) ^ 3) := by
          rw [mul_pow]; ring
      _ = 0 := by rw [hcoeff]; ring
  -- Now `2 * ∑ i ∈ range (c + 1), f i = ∑ (f i + f (c - i)) = 0`!
  have h2 : (2 : ℂ) * ∑ i ∈ range (c + 1), f i = 0 := by
    have href : ∑ i ∈ range (c + 1), f (c - i) = ∑ i ∈ range (c + 1), f i :=
      Finset.sum_range_reflect f (c + 1)
    calc (2 : ℂ) * ∑ i ∈ range (c + 1), f i
        = ∑ i ∈ range (c + 1), f i + ∑ i ∈ range (c + 1), f (c - i) := by rw [href]; ring
      _ = ∑ i ∈ range (c + 1), (f i + f (c - i)) := (sum_add_distrib).symm
      _ = ∑ i ∈ range (c + 1), (0 : ℂ) := sum_congr rfl fun i hi => hpair i (Nat.lt_succ_iff.mp (mem_range.mp hi))
      _ = 0 := sum_const_zero
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Helper: in `RatFunc ℚ`, `1 - RatFunc.X ^ k ≠ 0` for any nonzero `k : ℤ`. -/
lemma one_sub_ratFunc_X_zpow_ne_zero {k : ℤ} (hk : k ≠ 0) :
    (1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ k ≠ 0 := by
  have hX_ne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hpos : ∀ m : ℕ, 0 < m → (1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ m ≠ 0 := by
    intro m hm hz
    have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ m) = 0 := by
      simpa [RatFunc.algebraMap_X] using hz
    have h2 : (1 - X ^ m : Polynomial ℚ) = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h1
    have hcoeff := congr_arg (fun p : Polynomial ℚ => p.coeff m) h2
    simp [coeff_one, hm.ne'] at hcoeff
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · lift (-k) to ℕ using (by omega) with m hm
    have hm0 : 0 < m := by omega
    have hk_eq : k = -(m : ℤ) := by omega
    rw [hk_eq, zpow_neg, zpow_natCast]
    intro hz
    have hinv : ((RatFunc.X : RatFunc ℚ) ^ m)⁻¹ = 1 := (sub_eq_zero.mp hz).symm
    have h1 : (RatFunc.X : RatFunc ℚ) ^ m = 1 := inv_eq_one.mp hinv
    exact hpos m hm0 (by rw [h1, sub_self])
  · lift k to ℕ using (by omega) with m hm
    have hm0 : 0 < m := by omega
    rw [zpow_natCast]
    exact hpos m hm0

/-- Converse of `ratCongrZero_cyclotomic_of_sum_aeval_zero`:
if `ratCongrZero (Φ_d) (∑ P_i / Q_i)` where each `Q_i` is coprime to `Φ_d`, then
`∑ aeval ζ (P_i) / aeval ζ (Q_i) = 0`. -/
lemma sum_aeval_zero_of_ratCongrZero_cyclotomic {ι : Type*} {d : ℕ} (hd : 0 < d)
    (s : Finset ι) (P Q : ι → Polynomial ℚ)
    (hQ_ne : ∀ i ∈ s, Q i ≠ 0)
    (hQ_cop : ∀ i ∈ s, IsCoprime (Q i) (cyclotomic d ℚ))
    (hcongr : ratCongrZero (cyclotomic d ℚ)
      (∑ i ∈ s, algebraMap (Polynomial ℚ) (RatFunc ℚ) (P i) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q i))) :
    ∑ i ∈ s, aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (P i) /
      aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (Q i) = 0 := by
  classical
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have hroot : aeval ζ (cyclotomic d ℚ) = 0 := by
    have := (isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
    simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
  have hcop_aeval : ∀ R : Polynomial ℚ, IsCoprime R (cyclotomic d ℚ) → aeval ζ R ≠ 0 := by
    intro R hcop hz
    have hdvd : cyclotomic d ℚ ∣ R := cyclotomic_dvd_of_aeval_exp_eq_zero hd hz
    exact (cyclotomic.irreducible_rat hd).not_isUnit (hcop.symm.isUnit_of_dvd' dvd_rfl hdvd)
  rcases hcongr with ⟨N, D, hD_ne, hD_cop, hD_dvd, hEq⟩
  set D0 : Polynomial ℚ := ∏ i ∈ s, Q i
  set N0 : Polynomial ℚ := ∑ i ∈ s, P i * ∏ j ∈ s.erase i, Q j
  have hD0_ne : D0 ≠ 0 := prod_ne_zero_iff.mpr hQ_ne
  have hD0_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) D0 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD0_ne
  have hD_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD_ne
  have hsum_eq : (∑ i ∈ s, algebraMap (Polynomial ℚ) (RatFunc ℚ) (P i) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q i)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) N0 / algebraMap (Polynomial ℚ) (RatFunc ℚ) D0 := by
    rw [eq_div_iff hD0_rf, sum_mul]
    simp only [N0, D0, map_sum, map_mul, map_prod]
    refine sum_congr rfl fun i hi => ?_
    have hQi : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hQ_ne i hi)
    rw [← mul_prod_erase s (fun j => algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q j)) hi]
    field_simp [hQi]
  have hcross : N0 * D = N * D0 := by
    have h := hsum_eq.symm.trans hEq
    have hm : algebraMap (Polynomial ℚ) (RatFunc ℚ) (N0 * D) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (N * D0) := by
      simp only [map_mul]
      exact (div_eq_div_iff hD0_rf hD_rf).mp h
    exact IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hm
  have hN_zero : aeval ζ N = 0 := by
    rcases hD_dvd with ⟨t, rfl⟩
    rw [map_mul, hroot, zero_mul]
  have hN0_zero : aeval ζ N0 = 0 := by
    have h := congr_arg (aeval ζ) hcross
    simp only [map_mul, hN_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (hcop_aeval D hD_cop)
  have hD0_z : aeval ζ D0 ≠ 0 := hcop_aeval D0 (IsCoprime.prod_left hQ_cop)
  have hN0_eq : aeval ζ N0 = aeval ζ D0 * ∑ i ∈ s, aeval ζ (P i) / aeval ζ (Q i) := by
    rw [mul_sum]
    simp only [N0, D0, map_sum, map_mul, map_prod]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase s (fun j => aeval ζ (Q j)) hi]
    have hQi := hcop_aeval (Q i) (hQ_cop i hi)
    field_simp [hQi]
  rw [hN0_eq] at hN0_zero
  exact (mul_eq_zero.mp hN0_zero).resolve_left hD0_z

/-- Inner sum vanishing for `L` at a primitive `d`-th root of unity `ζ` (for any odd `d > 1`),
proved directly from Lemma 3.1 (`quad_sum_eval`) in `RatFunc ℚ`! -/
lemma L_inner_sum_zero {d : ℕ} (hd : 1 < d) (hd_odd : d % 2 = 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    ∑ i ∈ range ((d - 1) / 2 + 1),
      (-1 : ℂ) ^ i * qInt ζ (6 * i + 1) * (qPoch ζ (ζ ^ 2) i) ^ 3 /
        (qPoch (ζ ^ 4) (ζ ^ 4) i) ^ 3 * ζ ^ (3 * i * i) = 0 := by
  intro ζ
  have hd0 : 0 < d := by omega
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0.ne'
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hd0.ne'
  have hcop4 : Nat.Coprime 4 d := by
    have : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd_odd)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using this.pow_left 2
  set M := (d - 1) / 2
  have h2M1 : 2 * M + 1 = d := by omega
  have hM_pos : 0 < M := by omega
  -- Apply `quad_sum_eval` in `RatFunc ℚ` with `A = q = RatFunc.X`, `M = (d - 1) / 2`!
  set q : RatFunc ℚ := RatFunc.X
  have hq_ne : q ≠ 0 := RatFunc.X_ne_zero
  have hquad : quadSum q q M = rhsS q q M := by
    refine quad_sum_eval hq_ne M q ?_ ?_
    · intro j hj1 _
      rw [← zpow_natCast q (2 * j)]
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
    · intro j hje _ _
      have hpow : q * q ^ j = q ^ (j + 1) := by
        rw [← zpow_one_add₀ hq_ne]; congr 1; ring
      rw [hpow]
      rcases hje with ⟨k, rfl⟩
      exact one_sub_ratFunc_X_zpow_ne_zero (by omega)
  -- Show `ratCongrZero (cyclotomic d ℚ) (rhsS q q M)`!
  have hr_pos : 0 < (M + 1) / 2 := by omega
  have hr_lt : (M + 1) / 2 < d := by omega
  have hrhs_congr : ratCongrZero (cyclotomic d ℚ) (rhsS q q M) := by
    unfold rhsS
    set r := (M + 1) / 2
    -- Rewrite `qPoch (q * q^(2*M)) (q^4)⁻¹ r` using `qPoch_inv_base` and `qPoch (q * q^(2-2M)) (q^4) r`
    -- by clearing negative powers via `q^(r * d)`!
    -- Even simpler: for each `j < r`:
    -- Numerator factor `j`: `1 - q^(d - 4*j) = (q^(4*j) - q^d) / q^(4*j)` (for `j = 0`: `1 - q^d`!).
    -- Denominator factor `j`: `1 - q^(3 - 2*M + 4*j) = 1 - q^(4 + 4*j - d) = (q^d - q^(4 + 4*j)) / q^d`!
    set N_poly : Polynomial ℚ :=
      X ^ (r * d) * ∏ j ∈ range r, (X ^ (4 * j) - X ^ d)
    set D_poly : Polynomial ℚ :=
      X ^ (2 * r * (r - 1)) * ∏ j ∈ range r, (X ^ d - X ^ (4 * (j + 1)))
    have hX_cop : IsCoprime (X : Polynomial ℚ) (cyclotomic d ℚ) := by
      have hirr := cyclotomic.irreducible_rat hd0
      rw [isCoprime_comm]
      refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd0.ne'⟩
      have hroot : aeval ζ (cyclotomic d ℚ) = 0 := by
        have := (isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
        simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
      rcases hdvd with ⟨t, ht⟩
      have h0 : aeval ζ (X : Polynomial ℚ) = 0 := by rw [ht, map_mul, hroot, zero_mul]
      simp at h0
      exact hζ_ne h0
    have hD_cop : IsCoprime D_poly (cyclotomic d ℚ) := by
      refine (hX_cop.pow_left).mul_left (IsCoprime.prod_left fun j hj => ?_)
      rw [mem_range] at hj
      -- `X^d - X^(4*(j+1))` is coprime to `Φ_d` since `aeval ζ = 1 - ζ^(4*(j+1)) ≠ 0`!
      have hirr := cyclotomic.irreducible_rat hd0
      rw [isCoprime_comm]
      refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd0.ne'⟩
      have hroot : aeval ζ (cyclotomic d ℚ) = 0 := by
        have := (isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
        simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
      rcases hdvd with ⟨t, ht⟩
      have h0 : aeval ζ (X ^ d - X ^ (4 * (j + 1)) : Polynomial ℚ) = 0 := by
        rw [ht, map_mul, hroot, zero_mul]
      simp only [map_sub, map_pow, aeval_X, hprim.pow_eq_one] at h0
      have hnd := hcop4.symm.dvd_of_dvd_mul_left (hprim.dvd_of_pow_eq_one _ (sub_eq_zero.mp h0).symm)
      have := Nat.le_of_dvd (Nat.succ_pos j) hnd
      omega
    have hD_ne : D_poly ≠ 0 := by
      intro hz; rw [hz] at hD_cop
      exact (cyclotomic.irreducible_rat hd0).not_isUnit (isCoprime_zero_left.mp hD_cop)
    have hN_dvd : cyclotomic d ℚ ∣ N_poly := by
      refine dvd_mul_of_dvd_right ?_ _
      have h0mem : (0 : ℕ) ∈ range r := mem_range.mpr hr_pos
      have hfac : (X ^ (4 * 0) - X ^ d : Polynomial ℚ) ∣ ∏ j ∈ range r, (X ^ (4 * j) - X ^ d) :=
        dvd_prod_of_mem _ h0mem
      refine dvd_trans ?_ hfac
      simpa using cyclotomic_dvd_one_sub_X_pow hd0
    refine ⟨N_poly, D_poly, hD_ne, hD_cop, hN_dvd, ?_⟩
    -- Verify `qPoch (q * q^(2*M)) (q^4)⁻¹ r / qPoch (q * q^(2 - 2*M)) (q^4) r = N_poly / D_poly` in `RatFunc ℚ`
    have hnum_rf : qPoch (q * q ^ (2 * M)) (q ^ 4)⁻¹ r =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (∏ j ∈ range r, (X ^ (4 * j) - X ^ d)) /
        q ^ (2 * r * (r - 1)) := by
      have htri : ∑ j ∈ range r, 4 * j = 2 * r * (r - 1) := by
        rw [← mul_sum, sum_range_id]
        rcases (Nat.even_mul_pred_self r).two_dvd with ⟨m, hm⟩
        rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]; linarith
      rw [eq_div_iff (pow_ne_zero _ hq_ne), ← htri, ← prod_pow_eq_pow_sum]
      simp only [qPoch, map_prod, map_sub, map_pow, RatFunc.algebraMap_X, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [sub_mul, one_mul, inv_pow, ← pow_mul]
      have hq4j : q ^ (4 * j) ≠ 0 := pow_ne_zero _ hq_ne
      have : q * q ^ (2 * M) * (q ^ (4 * j))⁻¹ * q ^ (4 * j) = q ^ d := by
        rw [mul_assoc, inv_mul_cancel₀ hq4j, mul_one, ← pow_succ', show 2 * M + 1 = d by omega]
      rw [this]
    have hden_rf : qPoch (q * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) r =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (∏ j ∈ range r, (X ^ d - X ^ (4 * (j + 1)))) /
        q ^ (r * d) := by
      have hsum_d : ∑ _j ∈ range r, d = r * d := by simp [smul_eq_mul]
      rw [eq_div_iff (pow_ne_zero _ hq_ne), ← hsum_d, ← prod_pow_eq_pow_sum]
      simp only [qPoch, map_prod, map_sub, map_pow, RatFunc.algebraMap_X, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [sub_mul, one_mul]
      congr 1
      have h1 : q * q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ j * q ^ d =
          q ^ ((1 : ℤ) + (2 - ((2 * M : ℕ) : ℤ)) + ((4 * j : ℕ) : ℤ) + (d : ℤ)) := by
        rw [← zpow_one_add₀ hq_ne, ← pow_mul, ← zpow_natCast q (4 * j), ← zpow_natCast q d,
          ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
      rw [h1]
      have hexp : (1 : ℤ) + (2 - ((2 * M : ℕ) : ℤ)) + ((4 * j : ℕ) : ℤ) + (d : ℤ) =
          ((4 * (j + 1) : ℕ) : ℤ) := by
        zify [h2M1]; omega
      rw [hexp, zpow_natCast]
    have hq_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) X = q := RatFunc.algebraMap_X
    rw [hnum_rf, hden_rf]
    simp only [N_poly, D_poly, map_mul, map_pow, hq_map]
    have hq1 : q ^ (2 * r * (r - 1)) ≠ 0 := pow_ne_zero _ hq_ne
    have hq2 : q ^ (r * d) ≠ 0 := pow_ne_zero _ hq_ne
    have hD_prod_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (∏ j ∈ range r, (X ^ d - X ^ (4 * (j + 1)))) ≠ 0 := by
      intro hz
      have h0 : (∏ j ∈ range r, (X ^ d - X ^ (4 * (j + 1))) : Polynomial ℚ) = 0 :=
        (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hz
      exact hD_ne (by simp [D_poly, h0])
    field_simp [hq1, hq2, hD_prod_ne]
  -- Now express each `s`-th term of `quadSum q q M` as `P_s / Q_s` with `IsCoprime Q_s Φ_d`!
  -- Notice `termS q q M s` has `(q/q)^s = 1`!
  -- And `qPoch (q^(-2M)) (q^2) s * q^(2*M*s) = ∏_{j=0}^{s-1} (q^(2*M) - q^(2*j))` (coprime? No, numerator!).
  -- Denominator `qPoch (q^(3 - 2*M)) (q^4) s * q^(s * d) = ∏_{j=0}^{s-1} (q^d - q^(4*(j+1)))` (coprime to `Φ_d` since `s ≤ M < d`!).
  set P_s : ℕ → Polynomial ℚ := fun s =>
    (-1) ^ s * qInt X (6 * s + 1) *
      (qPoch X (X ^ 2) s * qPoch (X ^ (d + 1)) (X ^ 2) s *
        ∏ j ∈ range s, (X ^ (2 * M) - X ^ (2 * j))) *
      X ^ (3 * s * s + s * d)
  set Q_s : ℕ → Polynomial ℚ := fun s =>
    qPoch (X ^ 4) (X ^ 4) s *
      (∏ j ∈ range s, (X ^ d - X ^ (4 * (j + 1)))) *
      qPoch (X ^ (4 + d)) (X ^ 4) s *
      X ^ (2 * M * s)
  have hQ_cop : ∀ s ∈ range (M + 1), IsCoprime (Q_s s) (cyclotomic d ℚ) := by
    intro s hs
    rw [mem_range] at hs
    have hX_cop : IsCoprime (X : Polynomial ℚ) (cyclotomic d ℚ) := by
      have hirr := cyclotomic.irreducible_rat hd0
      rw [isCoprime_comm]
      refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd0.ne'⟩
      have hroot : aeval ζ (cyclotomic d ℚ) = 0 := by
        have := (isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
        simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
      rcases hdvd with ⟨t, ht⟩
      have h0 : aeval ζ (X : Polynomial ℚ) = 0 := by rw [ht, map_mul, hroot, zero_mul]
      simp at h0; exact hζ_ne h0
    refine (((qPoch_X4_isCoprime_cyclotomic hd0 hcop4 (by omega)).mul_left ?_).mul_left ?_).mul_left
      hX_cop.pow_left
    · refine IsCoprime.prod_left fun j hj => ?_
      rw [mem_range] at hj
      have hirr := cyclotomic.irreducible_rat hd0
      rw [isCoprime_comm]
      refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd0.ne'⟩
      have hroot : aeval ζ (cyclotomic d ℚ) = 0 := by
        have := (isRoot_cyclotomic_iff (n := d) (R := ℂ)).mpr hprim
        simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
      rcases hdvd with ⟨t, ht⟩
      have h0 : aeval ζ (X ^ d - X ^ (4 * (j + 1)) : Polynomial ℚ) = 0 := by
        rw [ht, map_mul, hroot, zero_mul]
      simp only [map_sub, map_pow, aeval_X, hprim.pow_eq_one] at h0
      have hnd := hcop4.symm.dvd_of_dvd_mul_left (hprim.dvd_of_pow_eq_one _ (sub_eq_zero.mp h0).symm)
      have := Nat.le_of_dvd (Nat.succ_pos j) hnd
      omega
    · unfold qPoch
      refine IsCoprime.prod_left fun j hj => ?_
      rw [mem_range] at hj
      have hpow : (X ^ (4 + d) : Polynomial ℚ) * (X ^ 4) ^ j = X ^ (4 * (j + 1) + d) := by ring
      rw [hpow]
      refine one_sub_X_pow_isCoprime_cyclotomic hd0 fun hdvd => ?_
      have h4j : d ∣ 4 * (j + 1) := (Nat.dvd_add_left dvd_rfl).mp hdvd
      have hnd := hcop4.symm.dvd_of_dvd_mul_left h4j
      have := Nat.le_of_dvd (Nat.succ_pos j) hnd
      omega
  have hQ_ne : ∀ s ∈ range (M + 1), Q_s s ≠ 0 := by
    intro s hs hz
    have hcop := hQ_cop s hs
    rw [hz] at hcop
    exact (cyclotomic.irreducible_rat hd0).not_isUnit (isCoprime_zero_left.mp hcop)
  have hterm_eq : ∀ s ∈ range (M + 1),
      termS q q M s = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P_s s) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q_s s) := by
    intro s _
    unfold termS
    have hq1 : (1 : RatFunc ℚ) - q ≠ 0 := by
      simpa [zpow_one] using one_sub_ratFunc_X_zpow_ne_zero (k := 1) one_ne_zero
    have hqint : (1 - q * q ^ (6 * s)) / (1 - q) = qInt q (6 * s + 1) := by
      rw [div_eq_iff hq1, qInt_mul_one_sub, pow_succ']
    have hq_div : q / q = 1 := div_self hq_ne
    have h2M2 : 2 + 2 * M = d + 1 := by omega
    have h42M : 4 + 2 * M = 4 + d - 1 := by omega
    have hq4d : q * q ^ (4 + 2 * M) = q ^ (4 + d) := by
      rw [← pow_succ', show 4 + 2 * M + 1 = 4 + d by omega]
    have hN_neg : qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) s =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (∏ j ∈ range s, (X ^ (2 * M) - X ^ (2 * j))) /
        q ^ (2 * M * s) := by
      have hsum_2M : ∑ _j ∈ range s, (2 * M) = 2 * M * s := by simp [smul_eq_mul, mul_comm]
      rw [eq_div_iff (pow_ne_zero _ hq_ne), ← hsum_2M, ← prod_pow_eq_pow_sum]
      simp only [qPoch, map_prod, map_sub, map_pow, RatFunc.algebraMap_X, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [sub_mul, one_mul, zpow_neg, zpow_natCast, ← pow_mul]
      have : (q ^ (2 * M))⁻¹ * q ^ (2 * j) * q ^ (2 * M) = q ^ (2 * j) := by
        rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hq_ne), one_mul]
      rw [this]
    have hD_neg : qPoch (q * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) s =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (∏ j ∈ range s, (X ^ d - X ^ (4 * (j + 1)))) /
        q ^ (s * d) := by
      have hsum_d : ∑ _j ∈ range s, d = s * d := by simp [smul_eq_mul]
      rw [eq_div_iff (pow_ne_zero _ hq_ne), ← hsum_d, ← prod_pow_eq_pow_sum]
      simp only [qPoch, map_prod, map_sub, map_pow, RatFunc.algebraMap_X, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [sub_mul, one_mul]
      congr 1
      have h1 : q * q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ j * q ^ d =
          q ^ ((1 : ℤ) + (2 - ((2 * M : ℕ) : ℤ)) + ((4 * j : ℕ) : ℤ) + (d : ℤ)) := by
        rw [← zpow_one_add₀ hq_ne, ← pow_mul, ← zpow_natCast q (4 * j), ← zpow_natCast q d,
          ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
      rw [h1]
      have hexp : (1 : ℤ) + (2 - ((2 * M : ℕ) : ℤ)) + ((4 * j : ℕ) : ℤ) + (d : ℤ) =
          ((4 * (j + 1) : ℕ) : ℤ) := by zify [h2M1]; omega
      rw [hexp, zpow_natCast]
    have hqint_mul : (-1 : RatFunc ℚ) ^ s * (1 - q * q ^ (6 * s)) / (1 - q) =
        (-1 : RatFunc ℚ) ^ s * qInt q (6 * s + 1) := by
      rw [mul_div_assoc, hqint]
    have hq_map : algebraMap (Polynomial ℚ) (RatFunc ℚ) X = q := RatFunc.algebraMap_X
    rw [hqint_mul, hq_div, one_pow, mul_one, h2M2, hq4d, hN_neg, hD_neg]
    simp only [P_s, Q_s, map_mul, map_pow, map_neg, map_one, qInt_map, qPoch_map,
      hq_map, pow_add]
    have hq1' : q ^ (2 * M * s) ≠ 0 := pow_ne_zero _ hq_ne
    have hq2' : q ^ (s * d) ≠ 0 := pow_ne_zero _ hq_ne
    have hQs_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q_s s) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hQ_ne s ‹_›)
    have hQ1 : qPoch (q ^ 4) (q ^ 4) s ≠ 0 := by
      intro hz; apply hQs_rf; simp [Q_s, qPoch_map, hq_map, hz]
    have hQ2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (∏ j ∈ range s, (X ^ d - X ^ (4 * (j + 1)))) ≠ 0 := by
      intro hz; apply hQs_rf; simp [Q_s, hz]
    have hQ3 : qPoch (q ^ (4 + d)) (q ^ 4) s ≠ 0 := by
      intro hz; apply hQs_rf; simp [Q_s, qPoch_map, hq_map, hz]
    field_simp [hq1', hq2', hQ1, hQ2, hQ3]
  have hsum_congr : ratCongrZero (cyclotomic d ℚ)
      (∑ s ∈ range (M + 1), algebraMap (Polynomial ℚ) (RatFunc ℚ) (P_s s) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q_s s)) := by
    have hEq : (∑ s ∈ range (M + 1), algebraMap (Polynomial ℚ) (RatFunc ℚ) (P_s s) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q_s s)) = quadSum q q M :=
      (sum_congr rfl hterm_eq).symm
    rw [hEq, hquad]
    exact hrhs_congr
  have haeval_zero := sum_aeval_zero_of_ratCongrZero_cyclotomic hd0 (range (M + 1)) P_s Q_s
    hQ_ne hQ_cop hsum_congr
  -- Show each term `aeval ζ (P_s s) / aeval ζ (Q_s s)` equals the desired summand!
  rw [← haeval_zero]
  refine sum_congr rfl fun s hs => ?_
  have hζd : ζ ^ d = 1 := hprim.pow_eq_one
  have hζ2M : ζ ^ (2 * M) = ζ⁻¹ := by
    apply mul_left_cancel₀ hζ_ne
    rw [mul_inv_cancel₀ hζ_ne, ← pow_succ', h2M1, hζd]
  have hP_eval : aeval ζ (P_s s) =
      (-1 : ℂ) ^ s * qInt ζ (6 * s + 1) * (qPoch ζ (ζ ^ 2) s) ^ 3 *
      (ζ ^ (2 * M)) ^ s * ζ ^ (3 * s * s) := by
    simp only [P_s, map_mul, map_pow, map_neg, map_one, map_prod, map_sub, aeval_X]
    have hqi : aeval ζ (qInt (X : Polynomial ℚ) (6 * s + 1)) = qInt ζ (6 * s + 1) := by
      unfold qInt; simp
    have hqp1 : aeval ζ (qPoch (X : Polynomial ℚ) (X ^ 2) s) = qPoch ζ (ζ ^ 2) s := by
      unfold qPoch; simp
    have hqp2 : aeval ζ (qPoch (X ^ (d + 1) : Polynomial ℚ) (X ^ 2) s) = qPoch ζ (ζ ^ 2) s := by
      unfold qPoch; simp [pow_succ, hζd]
    have hqp3 : ∏ j ∈ range s, (ζ ^ (2 * M) - ζ ^ (2 * j)) =
        (ζ ^ (2 * M)) ^ s * qPoch ζ (ζ ^ 2) s := by
      have hc : (ζ ^ (2 * M)) ^ s = ∏ _j ∈ range s, ζ ^ (2 * M) := by simp
      rw [qPoch, hc, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one, hζ2M]
      have : ζ⁻¹ * (ζ * (ζ ^ 2) ^ j) = ζ ^ (2 * j) := by
        rw [← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul, ← pow_mul]
      rw [this]
    have hsd : ζ ^ (3 * s * s + s * d) = ζ ^ (3 * s * s) := by
      rw [pow_add, mul_comm s d, pow_mul ζ d s, hζd, one_pow, mul_one]
    rw [hqi, hqp1, hqp2, hqp3, hsd]
    ring
  have hQ_eval : aeval ζ (Q_s s) =
      (qPoch (ζ ^ 4) (ζ ^ 4) s) ^ 3 * (ζ ^ (2 * M)) ^ s := by
    simp only [Q_s, map_mul, map_pow, map_prod, map_sub, aeval_X]
    have hq1 : aeval ζ (qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) s) = qPoch (ζ ^ 4) (ζ ^ 4) s := by
      unfold qPoch; simp
    have hq2 : ∏ j ∈ range s, (ζ ^ d - ζ ^ (4 * (j + 1))) = qPoch (ζ ^ 4) (ζ ^ 4) s := by
      unfold qPoch
      refine prod_congr rfl fun j _ => ?_
      rw [hζd]; congr 1; ring
    have hq3 : aeval ζ (qPoch (X ^ (4 + d) : Polynomial ℚ) (X ^ 4) s) = qPoch (ζ ^ 4) (ζ ^ 4) s := by
      unfold qPoch
      simp only [map_prod, map_sub, map_one, map_mul, map_pow, aeval_X, pow_add, hζd, mul_one]
    rw [hq1, hq2, hq3, ← pow_mul]
    ring
  rw [hP_eval, hQ_eval]
  have h2Ms_ne : (ζ ^ (2 * M)) ^ s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hζ_ne)
  field_simp [h2Ms_ne]

/-- Block factorization of `(X; X^s)_{b*d + i}` when `i ≤ c` where `1 + s * c = d * m0`. -/
lemma qPoch_step_block_factor {d s c m0 : ℕ} (hd : 1 < d) (hc_lt : c < d)
    (hc : 1 + s * c = d * m0) (b i : ℕ) (hi : i ≤ c) :
    ∃ P : Polynomial ℚ,
      qPoch (X : Polynomial ℚ) (X ^ s) (b * d + i) = (1 - X ^ d) ^ b * P ∧
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
      aeval ζ P =
        (∏ j ∈ range b, ((s * j + m0 : ℕ) : ℂ)) *
        (∏ k ∈ (range d).erase c, (1 - ζ ^ (1 + s * k))) ^ b *
        qPoch ζ (ζ ^ s) i := by
  have hd0 : 0 < d := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0.ne'
  induction b with
  | zero =>
    refine ⟨qPoch X (X ^ s) i, by simp, ?_⟩
    simp only [range_zero, prod_empty, pow_zero, one_mul]
    unfold qPoch
    simp
  | succ b ih =>
    rcases ih with ⟨P, hP_eq, hP_eval⟩
    have hsplit : (b + 1) * d + i = (b * d + i) + d := by ring
    rw [hsplit, qPoch_add, hP_eq]
    set j0 : ℕ := c - i
    have hj0_mem : j0 ∈ range d := mem_range.mpr (by omega)
    have hblock : qPoch ((X : Polynomial ℚ) * (X ^ s) ^ (b * d + i)) (X ^ s) d =
        (1 - X ^ d) * qInt (X ^ d) (s * b + m0) *
        ∏ j ∈ (range d).erase j0, (1 - X * (X ^ s) ^ (b * d + i) * (X ^ s) ^ j) := by
      unfold qPoch
      rw [← mul_prod_erase (range d) _ hj0_mem, mul_assoc]
      congr 1
      have hpow : (X : Polynomial ℚ) * ((X ^ s) ^ (b * d + i) * (X ^ s) ^ j0) =
          X ^ ((s * b + m0) * d) := by
        have hexp : 1 + s * (b * d + i) + s * j0 = (s * b + m0) * d := by
          have : i + j0 = c := by omega
          calc 1 + s * (b * d + i) + s * j0
              = (1 + s * c) + s * b * d := by nlinarith
            _ = d * m0 + s * b * d := by rw [hc]
            _ = (s * b + m0) * d := by ring
        calc (X : Polynomial ℚ) * ((X ^ s) ^ (b * d + i) * (X ^ s) ^ j0)
            = X ^ (1 + s * (b * d + i) + s * j0) := by ring
          _ = X ^ ((s * b + m0) * d) := by rw [hexp]
      rw [hpow, one_sub_X_pow_mul_eq]
    rw [hblock]
    set R : Polynomial ℚ :=
      ∏ j ∈ (range d).erase j0, (1 - X * (X ^ s) ^ (b * d + i) * (X ^ s) ^ j)
    refine ⟨P * (qInt (X ^ d) (s * b + m0) * R), ?_, ?_⟩
    · rw [pow_succ]; ring
    · simp only [map_mul, hP_eval, prod_range_succ]
      have hqint_eval : aeval ζ (qInt (X ^ d : Polynomial ℚ) (s * b + m0)) =
          ((s * b + m0 : ℕ) : ℂ) := by
        unfold qInt
        simp only [map_sum, map_pow, aeval_X, hprim.pow_eq_one, one_pow, sum_const,
          card_range, nsmul_eq_mul, mul_one]
      have hR_eval : aeval ζ R = ∏ k ∈ (range d).erase c, (1 - ζ ^ (1 + s * k)) := by
        simp only [R, map_prod, map_sub, map_one, map_mul, map_pow, aeval_X]
        refine Finset.prod_bij (fun j _ => (i + j) % d) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : j ≠ j0 := (mem_erase.mp hj).1
          have hlt : j < d := mem_range.mp (mem_erase.mp hj).2
          rw [mem_erase, mem_range]
          refine ⟨?_, Nat.mod_lt _ hd0⟩
          intro heq
          by_cases hsum : i + j < d
          · rw [Nat.mod_eq_of_lt hsum] at heq; omega
          · have hsub : (i + j) % d = i + j - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at heq; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have hlt₁ : j₁ < d := mem_range.mp (mem_erase.mp hj₁).2
          have hlt₂ : j₂ < d := mem_range.mp (mem_erase.mp hj₂).2
          by_cases h1 : i + j₁ < d <;> by_cases h2 : i + j₂ < d
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        · intro k hk
          have hkne : k ≠ c := (mem_erase.mp hk).1
          have hklt : k < d := mem_range.mp (mem_erase.mp hk).2
          refine ⟨(k + d - i) % d, ?_, ?_⟩
          · rw [mem_erase, mem_range]
            refine ⟨?_, Nat.mod_lt _ hd0⟩
            intro heq
            by_cases hki : i ≤ k
            · have : (k + d - i) % d = k - i := by
                rw [show k + d - i = (k - i) + d by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this] at heq; omega
            · have : (k + d - i) % d = k + d - i := Nat.mod_eq_of_lt (by omega)
              rw [this] at heq; omega
          · by_cases hki : i ≤ k
            · have h1 : (k + d - i) % d = k - i := by
                rw [show k + d - i = (k - i) + d by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [h1, show i + (k - i) = k by omega, Nat.mod_eq_of_lt (by omega)]
            · have h1 : (k + d - i) % d = k + d - i := Nat.mod_eq_of_lt (by omega)
              rw [h1, show i + (k + d - i) = k + d by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
        · intro j _
          congr 1
          have hpow1 : ζ * (ζ ^ s) ^ (b * d + i) * (ζ ^ s) ^ j =
              ζ * ((ζ ^ d) ^ b) ^ s * (ζ ^ (i + j)) ^ s := by ring
          have hpow2 : ζ ^ (1 + s * ((i + j) % d)) = ζ * (ζ ^ ((i + j) % d)) ^ s := by
            rw [pow_add, pow_one, mul_comm s, pow_mul]
          rw [hpow1, hpow2, hprim.pow_eq_one, one_pow, one_pow, mul_one]
          congr 2
          conv_lhs => rw [← Nat.div_add_mod (i + j) d]
          rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
      rw [hqint_eval, hR_eval]
      ring

/-- Extra factor of `(1 - X^d)` divides `(X; X^s)_{b*d + i}` whenever `c < i < d`. -/
lemma qPoch_step_block_dvd {d s c m0 : ℕ} (hc_lt : c < d)
    (hc : 1 + s * c = d * m0) (b i : ℕ) (hi_gt : c < i) (hi_lt : i < d) :
    (1 - X ^ d : Polynomial ℚ) ^ (b + 1) ∣ qPoch (X : Polynomial ℚ) (X ^ s) (b * d + i) := by
  induction b with
  | zero =>
    simp only [zero_add, pow_one, zero_mul]
    have hc_mem : c ∈ range i := mem_range.mpr hi_gt
    unfold qPoch
    rw [← mul_prod_erase (range i) _ hc_mem]
    refine dvd_mul_of_dvd_left ?_ _
    have hpow : (X : Polynomial ℚ) * (X ^ s) ^ c = X ^ (m0 * d) := by
      calc (X : Polynomial ℚ) * (X ^ s) ^ c = X ^ (1 + s * c) := by ring
        _ = X ^ (d * m0) := by rw [hc]
        _ = X ^ (m0 * d) := by rw [mul_comm]
    rw [hpow, one_sub_X_pow_mul_eq]
    exact dvd_mul_right _ _
  | succ b ih =>
    have hsplit : (b + 1) * d + i = (b * d + i) + d := by ring
    rw [hsplit, qPoch_add, pow_succ]
    refine mul_dvd_mul ih ?_
    set j0 : ℕ := c + d - i
    have hj0_mem : j0 ∈ range d := mem_range.mpr (by omega)
    unfold qPoch
    rw [← mul_prod_erase (range d) _ hj0_mem]
    refine dvd_mul_of_dvd_left ?_ _
    have hpow : (X : Polynomial ℚ) * (X ^ s) ^ (b * d + i) * (X ^ s) ^ j0 =
        X ^ ((s * (b + 1) + m0) * d) := by
      have hexp : 1 + s * (b * d + i) + s * j0 = (s * (b + 1) + m0) * d := by
        have : i + j0 = c + d := by omega
        calc 1 + s * (b * d + i) + s * j0
            = (1 + s * c) + s * (b + 1) * d := by nlinarith
          _ = d * m0 + s * (b + 1) * d := by rw [hc]
          _ = (s * (b + 1) + m0) * d := by ring
      calc (X : Polynomial ℚ) * (X ^ s) ^ (b * d + i) * (X ^ s) ^ j0
          = X ^ (1 + s * (b * d + i) + s * j0) := by ring
        _ = X ^ ((s * (b + 1) + m0) * d) := by rw [hexp]
    rw [hpow, one_sub_X_pow_mul_eq]
    exact dvd_mul_right _ _

/-- Splitting a sum over `range (m * d)` into `m` blocks of length `d`. -/
lemma sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (m d : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (m * d), f k = ∑ b ∈ range m, ∑ i ∈ range d, f (b * d + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `L_rat n ≡ 0 (mod Φ_d)` for every odd divisor `d > 1` of `n`. -/
theorem L_rat_congr_zero_mod_cyclotomic {n d : ℕ} (hd : 1 < d) (hd_odd : d % 2 = 1)
    (hdvd : d ∣ n) : ratCongrZero (cyclotomic d ℚ) (L_rat n) := by
  rcases hdvd with ⟨m, rfl⟩
  rw [L_rat, mul_comm d m, sum_range_mul_blocks]
  refine ratCongrZero_sum (range m) _ fun b _ => ?_
  set c : ℕ := (d - 1) / 2
  have hc_lt : c < d := by omega
  have hc_eq : 1 + 2 * c = d * 1 := by omega
  have hsplit : ∑ i ∈ range d,
      (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (6 * (b * d + i) + 1) *
        (qPoch RatFunc.X (RatFunc.X ^ 2) (b * d + i)) ^ 3 /
        (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
        RatFunc.X ^ (3 * (b * d + i) * (b * d + i)) =
      (∑ i ∈ range (c + 1),
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (6 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 2) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (3 * (b * d + i) * (b * d + i))) +
      (∑ i ∈ Finset.Ico (c + 1) d,
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (6 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 2) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (3 * (b * d + i) * (b * d + i))) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (f := fun i =>
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (6 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 2) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (3 * (b * d + i) * (b * d + i))) (by omega : 0 ≤ c + 1) (by omega : c + 1 ≤ d)]
  rw [hsplit]
  refine ratCongrZero_add ?_ ?_
  · -- First part: `i ∈ range (c + 1)` vanishes at `ζ` by `L_inner_sum_zero`!
    have hd0 : 0 < d := by omega
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0.ne'
    have hζd : ζ ^ d = 1 := hprim.pow_eq_one
    have hζ_ne1 : ζ ≠ 1 := hprim.ne_one hd
    have hP_ex : ∀ i ∈ range (c + 1),
        ∃ P : Polynomial ℚ,
          qPoch (X : Polynomial ℚ) (X ^ 2) (b * d + i) = (1 - X ^ d) ^ b * P ∧
          aeval ζ P =
            (∏ j ∈ range b, ((2 * j + 1 : ℕ) : ℂ)) *
            (∏ k ∈ (range d).erase c, (1 - ζ ^ (1 + 2 * k))) ^ b *
            qPoch ζ (ζ ^ 2) i :=
      fun i hi => qPoch_step_block_factor hd hc_lt hc_eq b i (by rw [mem_range] at hi; omega)
    have hQ_ex : ∀ i ∈ range (c + 1),
        ∃ Q : Polynomial ℚ,
          Q ≠ 0 ∧ IsCoprime Q (cyclotomic d ℚ) ∧
          qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (b * d + i) = (1 - X ^ d) ^ b * Q ∧
          aeval ζ Q =
            (∏ j ∈ range b, (4 * (j + 1) : ℂ) * qPoch (ζ ^ 4) (ζ ^ 4) (d - 1)) *
            qPoch (ζ ^ 4) (ζ ^ 4) i :=
      fun i hi => qPoch_X4_block_factor hd hd_odd b i (by rw [mem_range] at hi; omega)
    choose Pf hPf_eq hPf_eval using hP_ex
    choose Qf hQf_ne hQf_cop hQf_eq hQf_eval using hQ_ex
    set Num : ℕ → Polynomial ℚ := fun i =>
      if hi : i ∈ range (c + 1) then
        (-1) ^ (b * d + i) * qInt X (6 * (b * d + i) + 1) * (Pf i hi) ^ 3 *
          X ^ (3 * (b * d + i) * (b * d + i))
      else 0
    set Den : ℕ → Polynomial ℚ := fun i =>
      if hi : i ∈ range (c + 1) then (Qf i hi) ^ 3 else 1
    have h1Xd_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
      intro h0
      have h1 : (1 - X ^ d : Polynomial ℚ).eval 0 = 0 := by rw [h0]; simp
      simp [hd0.ne'] at h1
    have hterm : ∀ i ∈ range (c + 1),
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (6 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 2) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (3 * (b * d + i) * (b * d + i)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Num i) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Den i) := by
      intro i hi
      simp only [Num, Den, dif_pos hi]
      have hP_rf : qPoch (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ 2) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * Pf i hi) := by
        rw [← hPf_eq i hi, qPoch_map]; simp [RatFunc.algebraMap_X]
      have hQ_rf : qPoch (RatFunc.X ^ 4 : RatFunc ℚ) (RatFunc.X ^ 4) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * Qf i hi) := by
        rw [← hQf_eq i hi, qPoch_map]; simp [RatFunc.algebraMap_X]
      rw [hP_rf, hQ_rf]
      simp only [map_mul, map_pow, map_neg, map_one, qInt_map, RatFunc.algebraMap_X]
      have hpow_ne : ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ^ b) ^ 3 ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ h1Xd_ne)
      rw [mul_pow, mul_pow]
      have hcancel : ∀ (A B C D : RatFunc ℚ), C ≠ 0 →
          A * (C * B) / (C * D) = A * B / D := by
        intro A B C D hC
        rw [← mul_assoc, mul_comm A C, mul_assoc, mul_div_mul_left _ _ hC]
      rw [hcancel _ _ _ _ hpow_ne]
      ring
    rw [Finset.sum_congr rfl hterm]
    refine ratCongrZero_cyclotomic_of_sum_aeval_zero hd0 (range (c + 1)) Num Den ?_ ?_ ?_
    · intro i hi
      simp only [Den, dif_pos hi]
      exact pow_ne_zero 3 (hQf_ne i hi)
    · intro i hi
      simp only [Den, dif_pos hi]
      exact (hQf_cop i hi).pow_left
    · set C_L : ℂ :=
        (-1 : ℂ) ^ (b * d) *
        ((∏ j ∈ range b, ((2 * j + 1 : ℕ) : ℂ)) *
          (∏ k ∈ (range d).erase c, (1 - ζ ^ (1 + 2 * k))) ^ b) ^ 3 /
        (∏ j ∈ range b, (4 * (j + 1) : ℂ) * qPoch (ζ ^ 4) (ζ ^ 4) (d - 1)) ^ 3
      have hsum_fac :
          ∑ i ∈ range (c + 1), aeval ζ (Num i) / aeval ζ (Den i) =
          C_L * ∑ i ∈ range (c + 1),
            (-1 : ℂ) ^ i * qInt ζ (6 * i + 1) * (qPoch ζ (ζ ^ 2) i) ^ 3 /
              (qPoch (ζ ^ 4) (ζ ^ 4) i) ^ 3 * ζ ^ (3 * i * i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Num, Den, dif_pos hi, map_mul, map_pow, map_neg, map_one, aeval_X,
          hPf_eval i hi, hQf_eval i hi]
        have hqi : aeval ζ (qInt (X : Polynomial ℚ) (6 * (b * d + i) + 1)) =
            qInt ζ (6 * i + 1) := by
          have h1 : aeval ζ (qInt (X : Polynomial ℚ) (6 * (b * d + i) + 1)) =
              qInt ζ (6 * (b * d + i) + 1) := by unfold qInt; simp
          rw [h1]
          apply mul_right_cancel₀ (sub_ne_zero.mpr hζ_ne1.symm)
          rw [qInt_mul_one_sub, qInt_mul_one_sub]
          congr 1
          have hexp : 6 * (b * d + i) + 1 = (6 * i + 1) + d * (6 * b) := by ring
          rw [hexp, pow_add, pow_mul ζ d, hζd, one_pow, mul_one]
        have hζsq : ζ ^ (3 * (b * d + i) * (b * d + i)) = ζ ^ (3 * i * i) := by
          have hexp : 3 * (b * d + i) * (b * d + i) =
              3 * i * i + d * (3 * b * b * d + 6 * b * i) := by ring
          rw [hexp, pow_add, pow_mul ζ d, hζd, one_pow, mul_one]
        rw [hqi, hζsq, pow_add]
        dsimp only [C_L]
        ring
      rw [hsum_fac, L_inner_sum_zero hd hd_odd, mul_zero]
  · -- Second part: each term with `c < i < d` is individually `0 (mod Φ_d)`!
    refine ratCongrZero_sum (Finset.Ico (c + 1) d) _ fun i hi => ?_
    have hi_gt : c < i := by rw [Finset.mem_Ico] at hi; omega
    have hi_lt : i < d := by rw [Finset.mem_Ico] at hi; omega
    rcases qPoch_step_block_dvd hc_lt hc_eq b i hi_gt hi_lt with ⟨P, hP_eq⟩
    rcases qPoch_X4_block_factor hd hd_odd b i hi_lt with ⟨Q, hQ_ne, hQ_cop, hQ_eq, _⟩
    have h1Xd_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
      intro h0
      have h1 : (1 - X ^ d : Polynomial ℚ).eval 0 = 0 := by rw [h0]; simp
      have hd0 : 0 < d := by omega
      simp [hd0.ne'] at h1
    refine ⟨(-1) ^ (b * d + i) * qInt X (6 * (b * d + i) + 1) *
        (1 - X ^ d) ^ 3 * P ^ 3 * X ^ (3 * (b * d + i) * (b * d + i)),
      Q ^ 3, pow_ne_zero 3 hQ_ne, hQ_cop.pow_left, ?_, ?_⟩
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _
      exact dvd_pow (cyclotomic_dvd_one_sub_X_pow (by omega)) (by norm_num)
    · have hP_rf : qPoch (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ 2) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * ((1 - X ^ d) * P)) := by
        rw [← mul_assoc, ← pow_succ, ← hP_eq, qPoch_map]; simp [RatFunc.algebraMap_X]
      have hQ_rf : qPoch (RatFunc.X ^ 4 : RatFunc ℚ) (RatFunc.X ^ 4) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * Q) := by
        rw [← hQ_eq, qPoch_map]; simp [RatFunc.algebraMap_X]
      rw [hP_rf, hQ_rf]
      simp only [map_mul, map_pow, map_neg, map_one, qInt_map, RatFunc.algebraMap_X]
      have hpow_ne : ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ^ b) ^ 3 ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ h1Xd_ne)
      rw [mul_pow, mul_pow, mul_pow]
      have hcancel : ∀ (A B C D : RatFunc ℚ), C ≠ 0 →
          A * (C * B) / (C * D) = A * B / D := by
        intro A B C D hC
        rw [← mul_assoc, mul_comm A C, mul_assoc, mul_div_mul_left _ _ hC]
      rw [hcancel _ _ _ _ hpow_ne]
      ring

/-- `R_rat n ≡ 0 (mod Φ_d)` for every odd divisor `d > 1` of `n`. -/
theorem R_rat_congr_zero_mod_cyclotomic {n d : ℕ} (hd : 1 < d) (hd_odd : d % 2 = 1)
    (hdvd : d ∣ n) : ratCongrZero (cyclotomic d ℚ) (R_rat n) := by
  rcases hdvd with ⟨m, rfl⟩
  rw [R_rat, mul_comm d m, sum_range_mul_blocks]
  refine ratCongrZero_sum (range m) _ fun b _ => ?_
  set c : ℕ := cR d
  have hc_lt : c < d := cR_lt hd hd_odd
  set m0 : ℕ := if d % 4 = 1 then 1 else 3
  have hc_eq : 1 + 4 * c = d * m0 := by
    have h4 := four_mul_cR_add_one hd_odd
    dsimp only [c, m0]
    split_ifs at h4 ⊢ <;> omega
  have hsplit : ∑ i ∈ range d,
      (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (8 * (b * d + i) + 1) *
        (qPoch RatFunc.X (RatFunc.X ^ 4) (b * d + i)) ^ 3 /
        (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
        RatFunc.X ^ (2 * (b * d + i) * (b * d + i) + (b * d + i)) =
      (∑ i ∈ range (c + 1),
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (8 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 4) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (2 * (b * d + i) * (b * d + i) + (b * d + i))) +
      (∑ i ∈ Finset.Ico (c + 1) d,
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (8 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 4) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (2 * (b * d + i) * (b * d + i) + (b * d + i))) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (f := fun i =>
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (8 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 4) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (2 * (b * d + i) * (b * d + i) + (b * d + i)))
        (by omega : 0 ≤ c + 1) (by omega : c + 1 ≤ d)]
  rw [hsplit]
  refine ratCongrZero_add ?_ ?_
  · -- First part: `i ∈ range (c + 1)` vanishes at `ζ` by `R_inner_sum_zero`!
    have hd0 : 0 < d := by omega
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0.ne'
    have hζd : ζ ^ d = 1 := hprim.pow_eq_one
    have hζ_ne1 : ζ ≠ 1 := hprim.ne_one hd
    have hP_ex : ∀ i ∈ range (c + 1),
        ∃ P : Polynomial ℚ,
          qPoch (X : Polynomial ℚ) (X ^ 4) (b * d + i) = (1 - X ^ d) ^ b * P ∧
          aeval ζ P =
            (∏ j ∈ range b, ((4 * j + m0 : ℕ) : ℂ)) *
            (∏ k ∈ (range d).erase c, (1 - ζ ^ (1 + 4 * k))) ^ b *
            qPoch ζ (ζ ^ 4) i :=
      fun i hi => qPoch_step_block_factor hd hc_lt hc_eq b i (by rw [mem_range] at hi; omega)
    have hQ_ex : ∀ i ∈ range (c + 1),
        ∃ Q : Polynomial ℚ,
          Q ≠ 0 ∧ IsCoprime Q (cyclotomic d ℚ) ∧
          qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) (b * d + i) = (1 - X ^ d) ^ b * Q ∧
          aeval ζ Q =
            (∏ j ∈ range b, (4 * (j + 1) : ℂ) * qPoch (ζ ^ 4) (ζ ^ 4) (d - 1)) *
            qPoch (ζ ^ 4) (ζ ^ 4) i :=
      fun i hi => qPoch_X4_block_factor hd hd_odd b i (by rw [mem_range] at hi; omega)
    choose Pf hPf_eq hPf_eval using hP_ex
    choose Qf hQf_ne hQf_cop hQf_eq hQf_eval using hQ_ex
    set Num : ℕ → Polynomial ℚ := fun i =>
      if hi : i ∈ range (c + 1) then
        (-1) ^ (b * d + i) * qInt X (8 * (b * d + i) + 1) * (Pf i hi) ^ 3 *
          X ^ (2 * (b * d + i) * (b * d + i) + (b * d + i))
      else 0
    set Den : ℕ → Polynomial ℚ := fun i =>
      if hi : i ∈ range (c + 1) then (Qf i hi) ^ 3 else 1
    have h1Xd_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
      intro h0
      have h1 : (1 - X ^ d : Polynomial ℚ).eval 0 = 0 := by rw [h0]; simp
      simp [hd0.ne'] at h1
    have hterm : ∀ i ∈ range (c + 1),
        (-1 : RatFunc ℚ) ^ (b * d + i) * qInt RatFunc.X (8 * (b * d + i) + 1) *
          (qPoch RatFunc.X (RatFunc.X ^ 4) (b * d + i)) ^ 3 /
          (qPoch (RatFunc.X ^ 4) (RatFunc.X ^ 4) (b * d + i)) ^ 3 *
          RatFunc.X ^ (2 * (b * d + i) * (b * d + i) + (b * d + i)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Num i) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Den i) := by
      intro i hi
      simp only [Num, Den, dif_pos hi]
      have hP_rf : qPoch (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ 4) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * Pf i hi) := by
        rw [← hPf_eq i hi, qPoch_map]; simp [RatFunc.algebraMap_X]
      have hQ_rf : qPoch (RatFunc.X ^ 4 : RatFunc ℚ) (RatFunc.X ^ 4) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * Qf i hi) := by
        rw [← hQf_eq i hi, qPoch_map]; simp [RatFunc.algebraMap_X]
      rw [hP_rf, hQ_rf]
      simp only [map_mul, map_pow, map_neg, map_one, qInt_map, RatFunc.algebraMap_X]
      have hpow_ne : ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ^ b) ^ 3 ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ h1Xd_ne)
      rw [mul_pow, mul_pow]
      have hcancel : ∀ (A B C D : RatFunc ℚ), C ≠ 0 →
          A * (C * B) / (C * D) = A * B / D := by
        intro A B C D hC
        rw [← mul_assoc, mul_comm A C, mul_assoc, mul_div_mul_left _ _ hC]
      rw [hcancel _ _ _ _ hpow_ne]
      ring
    rw [Finset.sum_congr rfl hterm]
    refine ratCongrZero_cyclotomic_of_sum_aeval_zero hd0 (range (c + 1)) Num Den ?_ ?_ ?_
    · intro i hi
      simp only [Den, dif_pos hi]
      exact pow_ne_zero 3 (hQf_ne i hi)
    · intro i hi
      simp only [Den, dif_pos hi]
      exact (hQf_cop i hi).pow_left
    · set C_R : ℂ :=
        (-1 : ℂ) ^ (b * d) *
        ((∏ j ∈ range b, ((4 * j + m0 : ℕ) : ℂ)) *
          (∏ k ∈ (range d).erase c, (1 - ζ ^ (1 + 4 * k))) ^ b) ^ 3 /
        (∏ j ∈ range b, (4 * (j + 1) : ℂ) * qPoch (ζ ^ 4) (ζ ^ 4) (d - 1)) ^ 3
      have hsum_fac :
          ∑ i ∈ range (c + 1), aeval ζ (Num i) / aeval ζ (Den i) =
          C_R * ∑ i ∈ range (c + 1),
            (-1 : ℂ) ^ i * qInt ζ (8 * i + 1) * (qPoch ζ (ζ ^ 4) i) ^ 3 /
              (qPoch (ζ ^ 4) (ζ ^ 4) i) ^ 3 * ζ ^ (2 * i * i + i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Num, Den, dif_pos hi, map_mul, map_pow, map_neg, map_one, aeval_X,
          hPf_eval i hi, hQf_eval i hi]
        have hqi : aeval ζ (qInt (X : Polynomial ℚ) (8 * (b * d + i) + 1)) =
            qInt ζ (8 * i + 1) := by
          have h1 : aeval ζ (qInt (X : Polynomial ℚ) (8 * (b * d + i) + 1)) =
              qInt ζ (8 * (b * d + i) + 1) := by unfold qInt; simp
          rw [h1]
          apply mul_right_cancel₀ (sub_ne_zero.mpr hζ_ne1.symm)
          rw [qInt_mul_one_sub, qInt_mul_one_sub]
          congr 1
          have hexp : 8 * (b * d + i) + 1 = (8 * i + 1) + d * (8 * b) := by ring
          rw [hexp, pow_add, pow_mul ζ d, hζd, one_pow, mul_one]
        have hζsq : ζ ^ (2 * (b * d + i) * (b * d + i) + (b * d + i)) =
            ζ ^ (2 * i * i + i) := by
          have hexp : 2 * (b * d + i) * (b * d + i) + (b * d + i) =
              (2 * i * i + i) + d * (2 * b * b * d + 4 * b * i + b) := by ring
          rw [hexp, pow_add, pow_mul ζ d, hζd, one_pow, mul_one]
        rw [hqi, hζsq, pow_add]
        dsimp only [C_R]
        ring
      rw [hsum_fac, R_inner_sum_zero hd hd_odd, mul_zero]
  · -- Second part: each term with `c < i < d` is individually `0 (mod Φ_d)`!
    refine ratCongrZero_sum (Finset.Ico (c + 1) d) _ fun i hi => ?_
    have hi_gt : c < i := by rw [Finset.mem_Ico] at hi; omega
    have hi_lt : i < d := by rw [Finset.mem_Ico] at hi; omega
    rcases qPoch_step_block_dvd hc_lt hc_eq b i hi_gt hi_lt with ⟨P, hP_eq⟩
    rcases qPoch_X4_block_factor hd hd_odd b i hi_lt with ⟨Q, hQ_ne, hQ_cop, hQ_eq, _⟩
    have h1Xd_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
      intro h0
      have h1 : (1 - X ^ d : Polynomial ℚ).eval 0 = 0 := by rw [h0]; simp
      have hd0 : 0 < d := by omega
      simp [hd0.ne'] at h1
    refine ⟨(-1) ^ (b * d + i) * qInt X (8 * (b * d + i) + 1) *
        (1 - X ^ d) ^ 3 * P ^ 3 * X ^ (2 * (b * d + i) * (b * d + i) + (b * d + i)),
      Q ^ 3, pow_ne_zero 3 hQ_ne, hQ_cop.pow_left, ?_, ?_⟩
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _
      exact dvd_pow (cyclotomic_dvd_one_sub_X_pow (by omega)) (by norm_num)
    · have hP_rf : qPoch (RatFunc.X : RatFunc ℚ) (RatFunc.X ^ 4) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * ((1 - X ^ d) * P)) := by
        rw [← mul_assoc, ← pow_succ, ← hP_eq, qPoch_map]; simp [RatFunc.algebraMap_X]
      have hQ_rf : qPoch (RatFunc.X ^ 4 : RatFunc ℚ) (RatFunc.X ^ 4) (b * d + i) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - X ^ d) ^ b * Q) := by
        rw [← hQ_eq, qPoch_map]; simp [RatFunc.algebraMap_X]
      rw [hP_rf, hQ_rf]
      simp only [map_mul, map_pow, map_neg, map_one, qInt_map, RatFunc.algebraMap_X]
      have hpow_ne : ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - X ^ d)) ^ b) ^ 3 ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ h1Xd_ne)
      rw [mul_pow, mul_pow, mul_pow]
      have hcancel : ∀ (A B C D : RatFunc ℚ), C ≠ 0 →
          A * (C * B) / (C * D) = A * B / D := by
        intro A B C D hC
        rw [← mul_assoc, mul_comm A C, mul_assoc, mul_div_mul_left _ _ hC]
      rw [hcancel _ _ _ _ hpow_ne]
      ring

end ProperDivisorVanishing

end GuoWang
