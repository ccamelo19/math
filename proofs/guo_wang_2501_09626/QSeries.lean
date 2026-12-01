import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.RatFunc.Basic

open Finset Polynomial

namespace GuoWang

section BasicDefs

variable {R : Type*} [CommRing R]

/-- The `q`-integer `[k]_q = 1 + q + ... + q^(k-1)` in any commutative ring. -/
def qInt (q : R) (k : ℕ) : R :=
  ∑ i ∈ range k, q ^ i

/-- The `q`-shifted factorial `(a; r)_k = ∏_{j=0}^{k-1} (1 - a * r^j)`. -/
def qPoch (a r : R) (k : ℕ) : R :=
  ∏ j ∈ range k, (1 - a * r ^ j)

@[simp] lemma qInt_zero (q : R) : qInt q 0 = 0 := by
  simp [qInt]

@[simp] lemma qInt_one (q : R) : qInt q 1 = 1 := by
  simp [qInt]

lemma qInt_mul_one_sub (q : R) (k : ℕ) :
    qInt q k * (1 - q) = 1 - q ^ k := by
  induction k with
  | zero => simp [qInt]
  | succ k ih =>
    rw [qInt, sum_range_succ, add_mul, ← qInt, ih]
    ring

lemma one_sub_mul_qInt (q : R) (k : ℕ) :
    (1 - q) * qInt q k = 1 - q ^ k := by
  rw [mul_comm, qInt_mul_one_sub]

@[simp] lemma qInt_map {S : Type*} [CommRing S] (f : R →+* S) (q : R) (k : ℕ) :
    f (qInt q k) = qInt (f q) k := by
  simp [qInt, map_sum, map_pow]

@[simp] lemma qPoch_zero (a r : R) : qPoch a r 0 = 1 := by
  simp [qPoch]

@[simp] lemma qPoch_one (a r : R) : qPoch a r 1 = 1 - a := by
  simp [qPoch]

lemma qPoch_succ (a r : R) (k : ℕ) :
    qPoch a r (k + 1) = qPoch a r k * (1 - a * r ^ k) := by
  simp [qPoch, prod_range_succ]

lemma qPoch_succ' (a r : R) (k : ℕ) :
    qPoch a r (k + 1) = (1 - a) * qPoch (a * r) r k := by
  simp only [qPoch, prod_range_succ']
  rw [mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl fun j _ => ?_
    ring

lemma qPoch_add (a r : R) (m k : ℕ) :
    qPoch a r (m + k) = qPoch a r m * qPoch (a * r ^ m) r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, qPoch_succ, ih, qPoch_succ, mul_assoc]
    congr 2
    ring

lemma qPoch_eq_zero_of_exists {a r : R} {k : ℕ} (h : ∃ j < k, a * r ^ j = 1) :
    qPoch a r k = 0 := by
  rcases h with ⟨j, hj, h1⟩
  refine prod_eq_zero (mem_range.mpr hj) ?_
  rw [h1, sub_self]

@[simp] lemma qPoch_map {S : Type*} [CommRing S] (f : R →+* S) (a r : R) (k : ℕ) :
    f (qPoch a r k) = qPoch (f a) (f r) k := by
  simp [qPoch, map_prod, map_sub, map_one, map_mul, map_pow]

end BasicDefs

section FieldLemmas

variable {F : Type*} [Field F]

private lemma nat_tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]

/-- Reversal identity for `q`-shifted factorials:
`(a; r)_k = (-a)^k * r^(k*(k-1)/2) * (a⁻¹ * r^(1-k); r)_k`
expressed cleanly in `zpow` form. -/
lemma qPoch_reverse {a r : F} (ha : a ≠ 0) (hr : r ≠ 0) (k : ℕ) :
    qPoch a r k = (-a) ^ k * r ^ (k * (k - 1) / 2) *
      qPoch (a⁻¹ * r ^ (1 - (k : ℤ))) r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qPoch_succ, ih]
    have hshift : qPoch (a⁻¹ * r ^ (1 - ((k + 1 : ℕ) : ℤ))) r (k + 1) =
        (1 - a⁻¹ * r ^ (-(k : ℤ))) * qPoch (a⁻¹ * r ^ (1 - (k : ℤ))) r k := by
      rw [qPoch_succ']
      congr 2
      · push_cast; ring_nf
      · rw [mul_assoc, ← zpow_add_one₀ hr]
        congr 2
        push_cast; ring
    rw [hshift]
    have hpow' : (k + 1) * ((k + 1) - 1) / 2 = k * (k - 1) / 2 + k := by
      simpa using nat_tri_succ k
    rw [hpow', pow_add, pow_succ]
    have hfac : 1 - a * r ^ k = (-a) * r ^ k * (1 - a⁻¹ * r ^ (-(k : ℤ))) := by
      rw [zpow_neg, zpow_natCast]
      field_simp [ha, hr]
      ring
    rw [hfac]
    ring

/-- Converting base `r⁻¹` to base `r` in a `q`-shifted factorial. -/
lemma qPoch_inv_base {a r : F} (ha : a ≠ 0) (hr : r ≠ 0) (k : ℕ) :
    qPoch a r⁻¹ k = (-a) ^ k * r ^ (-( (k * (k - 1) / 2 : ℕ) : ℤ )) *
      qPoch a⁻¹ r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qPoch_succ, ih, qPoch_succ]
    have hpow : (k + 1) * ((k + 1) - 1) / 2 = k * (k - 1) / 2 + k := by
      simpa using nat_tri_succ k
    rw [hpow, Nat.cast_add, neg_add, zpow_add₀ hr, pow_succ]
    have hfac : 1 - a * r⁻¹ ^ k = (-a) * r ^ (-(k : ℤ)) * (1 - a⁻¹ * r ^ k) := by
      rw [inv_pow, zpow_neg, zpow_natCast]
      field_simp [ha, hr]
      ring
    rw [hfac]
    ring

end FieldLemmas

section CyclotomicHelpers

/-- `[n]_q = ∏_{d | n, d ≠ 1} Φ_d(q)` in `ℚ[q]` for `n ≥ 1`. -/
lemma qInt_eq_prod_cyclotomic {n : ℕ} (hn : 0 < n) :
    qInt (X : Polynomial ℚ) n = ∏ d ∈ n.divisors.erase 1, cyclotomic d ℚ := by
  have h1 : X ^ n - 1 = ∏ d ∈ n.divisors, cyclotomic d ℚ :=
    (prod_cyclotomic_eq_X_pow_sub_one hn ℚ).symm
  have hmem : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  rw [← mul_prod_erase n.divisors (fun d => cyclotomic d ℚ) hmem, cyclotomic_one] at h1
  have h2 : (X - 1 : Polynomial ℚ) * qInt (X : Polynomial ℚ) n = X ^ n - 1 := by
    have := one_sub_mul_qInt (X : Polynomial ℚ) n
    linear_combination -this
  have hne : (X - 1 : Polynomial ℚ) ≠ 0 := X_sub_C_ne_zero 1
  exact mul_left_cancel₀ hne (h2.trans h1)

/-- Distinct cyclotomic polynomials over `ℚ` are coprime. -/
lemma cyclotomic_isCoprime_of_ne {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hne : d₁ ≠ d₂) :
    IsCoprime (cyclotomic d₁ ℚ) (cyclotomic d₂ ℚ) := by
  have hirr₁ : Irreducible (cyclotomic d₁ ℚ) := cyclotomic.irreducible_rat hd₁
  have hirr₂ : Irreducible (cyclotomic d₂ ℚ) := cyclotomic.irreducible_rat hd₂
  refine hirr₁.coprime_iff_not_dvd.mpr fun hdvd => ?_
  have hassoc : Associated (cyclotomic d₁ ℚ) (cyclotomic d₂ ℚ) :=
    ((hirr₂.dvd_iff.mp hdvd).resolve_left hirr₁.not_isUnit).symm
  have heq : cyclotomic d₁ ℚ = cyclotomic d₂ ℚ :=
    eq_of_monic_of_associated (cyclotomic.monic d₁ ℚ) (cyclotomic.monic d₂ ℚ) hassoc
  -- Compare roots in `ℂ`: a primitive `d₁`-th root is a root of `Φ_{d₂}`, forcing `d₁ = d₂`.
  haveI : NeZero (d₁ : ℂ) := ⟨Nat.cast_ne_zero.mpr hd₁.ne'⟩
  haveI : NeZero (d₂ : ℂ) := ⟨Nat.cast_ne_zero.mpr hd₂.ne'⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d₁)) d₁ :=
    Complex.isPrimitiveRoot_exp d₁ hd₁.ne'
  have hroot₁ : aeval (Complex.exp (2 * Real.pi * Complex.I / d₁)) (cyclotomic d₁ ℚ) = 0 := by
    have := (isRoot_cyclotomic_iff (n := d₁) (R := ℂ)).mpr hprim
    simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
  rw [heq] at hroot₁
  have hprim₂ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d₁)) d₂ := by
    rw [← isRoot_cyclotomic_iff (n := d₂)]
    simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using hroot₁
  exact hne (hprim.unique hprim₂)

/-- For `n` coprime to `4`, `(q^4; q^4)_k` is coprime to `Φ_n(q)` for all `k < n`. -/
lemma qPoch_X4_isCoprime_cyclotomic {n k : ℕ} (hn : 0 < n) (hcop : Nat.Coprime 4 n) (hk : k < n) :
    IsCoprime (qPoch (X ^ 4 : Polynomial ℚ) (X ^ 4) k) (cyclotomic n ℚ) := by
  unfold qPoch
  refine IsCoprime.prod_left fun j hj => ?_
  rw [mem_range] at hj
  have hirr : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat hn
  rw [isCoprime_comm]
  refine hirr.coprime_iff_not_dvd.mpr fun hdvd => ?_
  -- Evaluate at a primitive `n`-th root of unity in `ℂ`.
  haveI : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hroot : aeval ζ (cyclotomic n ℚ) = 0 := by
    have := (isRoot_cyclotomic_iff (n := n) (R := ℂ)).mpr hprim
    simpa [IsRoot, aeval_def, eval₂_eq_eval_map, map_cyclotomic] using this
  have hval : aeval ζ (1 - X ^ 4 * (X ^ 4) ^ j : Polynomial ℚ) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, hroot, zero_mul]
  have hpow : ζ ^ (4 * (j + 1)) = 1 := by
    simp only [map_sub, map_one, map_mul, map_pow, aeval_X] at hval
    have : ζ ^ 4 * (ζ ^ 4) ^ j = 1 := sub_eq_zero.mp hval |>.symm
    calc ζ ^ (4 * (j + 1)) = ζ ^ 4 * (ζ ^ 4) ^ j := by ring
      _ = 1 := this
  have hndvd : n ∣ 4 * (j + 1) := hprim.dvd_of_pow_eq_one (4 * (j + 1)) hpow
  have hndvd' : n ∣ j + 1 := hcop.symm.dvd_of_dvd_mul_left hndvd
  have hle : n ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hndvd'
  omega

/-- Key divisibility combination:
if `Φ_n(q)^4 ∣ P` and `Φ_d(q) ∣ P` for every proper divisor `1 < d < n` of `n`,
then `[n]_q * Φ_n(q)^3 ∣ P`. -/
lemma dvd_qInt_mul_cyclotomic_cube {n : ℕ} (hn : 1 < n) {P : Polynomial ℚ}
    (h4 : cyclotomic n ℚ ^ 4 ∣ P)
    (hd : ∀ d ∈ n.divisors, 1 < d → d < n → cyclotomic d ℚ ∣ P) :
    qInt (X : Polynomial ℚ) n * cyclotomic n ℚ ^ 3 ∣ P := by
  have hn0 : 0 < n := by omega
  rw [qInt_eq_prod_cyclotomic hn0]
  have hmem : n ∈ n.divisors.erase 1 :=
    mem_erase.mpr ⟨hn.ne', Nat.mem_divisors.mpr ⟨dvd_rfl, hn0.ne'⟩⟩
  rw [← mul_prod_erase (n.divisors.erase 1) (fun d => cyclotomic d ℚ) hmem]
  have hrew : cyclotomic n ℚ * (∏ x ∈ (n.divisors.erase 1).erase n, cyclotomic x ℚ) *
      cyclotomic n ℚ ^ 3 =
      (∏ x ∈ (n.divisors.erase 1).erase n, cyclotomic x ℚ) * cyclotomic n ℚ ^ 4 := by
    ring
  rw [hrew]
  have hcop_prod : IsCoprime (∏ x ∈ (n.divisors.erase 1).erase n, cyclotomic x ℚ)
      (cyclotomic n ℚ ^ 4) := by
    refine IsCoprime.prod_left fun d hdm => ?_
    have hne : d ≠ n := (mem_erase.mp hdm).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (mem_erase.mp (mem_erase.mp hdm).2).2
    exact (cyclotomic_isCoprime_of_ne hd_pos hn0 hne).pow_right
  refine hcop_prod.mul_dvd ?_ h4
  -- Product of pairwise coprime `Φ_d` divides `P`
  have hpair : ((n.divisors.erase 1).erase n : Set ℕ).Pairwise
      (fun d₁ d₂ => IsCoprime (cyclotomic d₁ ℚ) (cyclotomic d₂ ℚ)) := by
    intro d₁ h₁ d₂ h₂ hne
    have h1p : 0 < d₁ := Nat.pos_of_mem_divisors (mem_erase.mp (mem_erase.mp h₁).2).2
    have h2p : 0 < d₂ := Nat.pos_of_mem_divisors (mem_erase.mp (mem_erase.mp h₂).2).2
    exact cyclotomic_isCoprime_of_ne h1p h2p hne
  refine Finset.prod_dvd_of_coprime hpair fun d hdm => ?_
  have hne_n : d ≠ n := (mem_erase.mp hdm).1
  have hne_1 : d ≠ 1 := (mem_erase.mp (mem_erase.mp hdm).2).1
  have hd_mem : d ∈ n.divisors := (mem_erase.mp (mem_erase.mp hdm).2).2
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
  have hd_le : d ≤ n := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd_mem)
  exact hd d hd_mem (by omega) (by omega)

end CyclotomicHelpers

end GuoWang
