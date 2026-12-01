import GuoWang.QSeries

open Finset

namespace GuoWang

section Terminating6Phi5

variable {F : Type*} [Field F]

/-- The `k`-th summand of the terminating very-well-poised `₆ϕ₅` series (unnormalized by RHS). -/
def term65 (a b Q : F) (m k : ℕ) : F :=
  (-1) ^ k * (1 - a * Q ^ (2 * k)) / (1 - a) *
    (qPoch a Q k * qPoch b Q k * qPoch (Q ^ (-(m : ℤ))) Q k) /
    (qPoch Q Q k * qPoch (a * Q / b) Q k * qPoch (a * Q ^ (m + 1)) Q k) *
    (a * Q ^ (m + 1) / b) ^ k * Q ^ (k * (k - 1) / 2)

/-- Right-hand side of the terminating `₆ϕ₅` summation. -/
def rhs65 (a b Q : F) (m : ℕ) : F :=
  qPoch (a * Q) Q m / qPoch (a * Q / b) Q m

/-- Unnormalized WZ companion function `G65` for `term65`. -/
def G65 (a b Q : F) (m k : ℕ) : F :=
  if k = 0 then 0
  else
    (-1) ^ k * (1 - a * Q ^ (m + 1)) / ((1 - a) * (1 - a * Q ^ (m + 1) / b)) *
      (qPoch a Q k * qPoch b Q k * qPoch (Q ^ (-((m + 1 : ℕ) : ℤ))) Q k) /
      (qPoch Q Q (k - 1) * qPoch (a * Q / b) Q (k - 1) * qPoch (a * Q ^ (m + 1)) Q k *
        (1 - Q ^ (-((m + 1 : ℕ) : ℤ)))) *
      (a * Q ^ (m + 1) / b) ^ k * Q ^ (k * (k - 1) / 2)

lemma term65_eq_zero_of_gt {a b Q : F} (hQ : Q ≠ 0) {m k : ℕ} (hk : m < k) :
    term65 a b Q m k = 0 := by
  unfold term65
  have h0 : qPoch (Q ^ (-(m : ℤ))) Q k = 0 := by
    refine qPoch_eq_zero_of_exists ⟨m, hk, ?_⟩
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hQ)]
  rw [h0]
  simp

lemma G65_eq_zero_of_gt {a b Q : F} (hQ : Q ≠ 0) {m k : ℕ} (hk : m + 1 < k) :
    G65 a b Q m k = 0 := by
  unfold G65
  split_ifs with h0
  · rfl
  · have hz : qPoch (Q ^ (-((m + 1 : ℕ) : ℤ))) Q k = 0 := by
      refine qPoch_eq_zero_of_exists ⟨m + 1, hk, ?_⟩
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero (m + 1) hQ)]
    rw [hz]
    simp

private lemma tri_succ_aux (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma term65_wz_alg {a b Q Qm Qj : F}
    (hb : b ≠ 0) (hQ : Q ≠ 0) (ha1 : 1 - a ≠ 0) (hQm : Qm ≠ 0)
    (h1 : 1 - (Qm * Q)⁻¹ ≠ 0)
    (h2 : 1 - a * (Qm * Q) / b ≠ 0)
    (h3 : 1 - a * (Qm * Qj * Q ^ 2) ≠ 0)
    (h4 : 1 - a * (Qm * Q) ≠ 0)
    (h5 : 1 - Qj * Q ≠ 0)
    (h6 : 1 - a * (Qj * Q) / b ≠ 0) :
    (1 - a * (Qj * Qj * Q ^ 2)) / (1 - a) * (1 - (Qm * Q)⁻¹) /
      ((1 - Qj * Q) * (1 - a * (Qj * Q) / b) * ((1 - a * (Qm * Qj * Q ^ 2)) / (1 - a * (Qm * Q)))) *
      (Qj * Q) -
    (1 - a * (Qm * Q)) / (1 - a * (Qm * Q) / b) *
      ((1 - a * (Qj * Qj * Q ^ 2)) / (1 - a) * (1 - Qj / Qm) /
        ((1 - Qj * Q) * (1 - a * (Qj * Q) / b))) =
    -(1 - a * (Qm * Q)) / ((1 - a) * (1 - a * (Qm * Q) / b)) *
      ((1 - a * (Qj * Q)) * (1 - b * (Qj * Q)) * ((1 - (Qm * Q)⁻¹) * (1 - Qj / Qm))) /
      ((1 - Qj * Q) * (1 - a * (Qj * Q) / b) * (1 - a * (Qm * Qj * Q ^ 2)) * (1 - (Qm * Q)⁻¹)) *
      (a * (Qm * Q) / b) * (Qj * Q) -
    (1 - a * (Qm * Q)) / ((1 - a) * (1 - a * (Qm * Q) / b)) *
      (1 - (Qm * Q)⁻¹) / (1 - (Qm * Q)⁻¹) := by
  have hD : (1 - a) * (1 - a * (Qm * Q) / b) * (1 - Qj * Q) * (1 - a * (Qj * Q) / b) *
      (1 - a * (Qm * Qj * Q ^ 2)) * (1 - (Qm * Q)⁻¹) * (b * Qm * Q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 h2) h5) h6) h3) h1)
      (mul_ne_zero (mul_ne_zero hb hQm) hQ)
  apply mul_right_cancel₀ hD
  have c_a1 : (1 - a)⁻¹ * (1 - a) = 1 := inv_mul_cancel₀ ha1
  have c_2 : (1 - a * (Qm * Q) / b)⁻¹ * (1 - a * (Qm * Q) / b) = 1 := inv_mul_cancel₀ h2
  have c_3 : (1 - a * (Qm * Qj * Q ^ 2))⁻¹ * (1 - a * (Qm * Qj * Q ^ 2)) = 1 := inv_mul_cancel₀ h3
  have c_5 : (1 - Qj * Q)⁻¹ * (1 - Qj * Q) = 1 := inv_mul_cancel₀ h5
  have c_6 : (1 - a * (Qj * Q) / b)⁻¹ * (1 - a * (Qj * Q) / b) = 1 := inv_mul_cancel₀ h6
  have c_1 : (1 - (Qm * Q)⁻¹)⁻¹ * (1 - (Qm * Q)⁻¹) = 1 := inv_mul_cancel₀ h1
  have c_b : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
  have c_Qm : Qm⁻¹ * Qm = 1 := inv_mul_cancel₀ hQm
  have c_Q : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  simp only [div_eq_mul_inv, mul_inv, inv_inv] at c_2 c_6 c_1 ⊢
  -- Clear the 6 factored denominators one by one using `c_a1, c_2, c_3, c_5, c_6, c_1`
  have eL : ((1 - a * (Qj * Qj * Q ^ 2)) * (1 - a)⁻¹ * (1 - Qm⁻¹ * Q⁻¹) *
        ((1 - Qj * Q)⁻¹ * (1 - a * (Qj * Q) * b⁻¹)⁻¹ * ((1 - a * (Qm * Qj * Q ^ 2))⁻¹ * (1 - a * (Qm * Q)))) *
        (Qj * Q) -
      (1 - a * (Qm * Q)) * (1 - a * (Qm * Q) * b⁻¹)⁻¹ *
        ((1 - a * (Qj * Qj * Q ^ 2)) * (1 - a)⁻¹ * (1 - Qj * Qm⁻¹) *
          ((1 - Qj * Q)⁻¹ * (1 - a * (Qj * Q) * b⁻¹)⁻¹))) *
      ((1 - a) * (1 - a * (Qm * Q) * b⁻¹) * (1 - Qj * Q) * (1 - a * (Qj * Q) * b⁻¹) *
        (1 - a * (Qm * Qj * Q ^ 2)) * (1 - Qm⁻¹ * Q⁻¹) * (b * Qm * Q)) =
      (1 - a * (Qj * Qj * Q ^ 2)) * (1 - Qm⁻¹ * Q⁻¹) * (1 - a * (Qm * Q)) * (Qj * Q) *
        ((1 - a * (Qm * Q) * b⁻¹) * (1 - Qm⁻¹ * Q⁻¹) * (b * Qm * Q)) *
        ((1 - a)⁻¹ * (1 - a)) * ((1 - Qj * Q)⁻¹ * (1 - Qj * Q)) *
        ((1 - a * (Qj * Q) * b⁻¹)⁻¹ * (1 - a * (Qj * Q) * b⁻¹)) *
        ((1 - a * (Qm * Qj * Q ^ 2))⁻¹ * (1 - a * (Qm * Qj * Q ^ 2))) -
      (1 - a * (Qm * Q)) * (1 - a * (Qj * Qj * Q ^ 2)) * (1 - Qj * Qm⁻¹) *
        ((1 - a * (Qm * Qj * Q ^ 2)) * (1 - Qm⁻¹ * Q⁻¹) * (b * Qm * Q)) *
        ((1 - a * (Qm * Q) * b⁻¹)⁻¹ * (1 - a * (Qm * Q) * b⁻¹)) *
        ((1 - a)⁻¹ * (1 - a)) * ((1 - Qj * Q)⁻¹ * (1 - Qj * Q)) *
        ((1 - a * (Qj * Q) * b⁻¹)⁻¹ * (1 - a * (Qj * Q) * b⁻¹)) := by ring
  have eR : (-(1 - a * (Qm * Q)) * ((1 - a)⁻¹ * (1 - a * (Qm * Q) * b⁻¹)⁻¹) *
        ((1 - a * (Qj * Q)) * (1 - b * (Qj * Q)) * ((1 - Qm⁻¹ * Q⁻¹) * (1 - Qj * Qm⁻¹))) *
        ((1 - Qj * Q)⁻¹ * (1 - a * (Qj * Q) * b⁻¹)⁻¹ * (1 - a * (Qm * Qj * Q ^ 2))⁻¹ * (1 - Qm⁻¹ * Q⁻¹)⁻¹) *
        (a * (Qm * Q) * b⁻¹) * (Qj * Q) -
      (1 - a * (Qm * Q)) * ((1 - a)⁻¹ * (1 - a * (Qm * Q) * b⁻¹)⁻¹) *
        (1 - Qm⁻¹ * Q⁻¹) * (1 - Qm⁻¹ * Q⁻¹)⁻¹) *
      ((1 - a) * (1 - a * (Qm * Q) * b⁻¹) * (1 - Qj * Q) * (1 - a * (Qj * Q) * b⁻¹) *
        (1 - a * (Qm * Qj * Q ^ 2)) * (1 - Qm⁻¹ * Q⁻¹) * (b * Qm * Q)) =
      -(1 - a * (Qm * Q)) * ((1 - a * (Qj * Q)) * (1 - b * (Qj * Q)) * ((1 - Qm⁻¹ * Q⁻¹) * (1 - Qj * Qm⁻¹))) *
        (a * (Qm * Q) * b⁻¹) * (Qj * Q) * (b * Qm * Q) *
        ((1 - a)⁻¹ * (1 - a)) * ((1 - a * (Qm * Q) * b⁻¹)⁻¹ * (1 - a * (Qm * Q) * b⁻¹)) *
        ((1 - Qj * Q)⁻¹ * (1 - Qj * Q)) * ((1 - a * (Qj * Q) * b⁻¹)⁻¹ * (1 - a * (Qj * Q) * b⁻¹)) *
        ((1 - a * (Qm * Qj * Q ^ 2))⁻¹ * (1 - a * (Qm * Qj * Q ^ 2))) *
        ((1 - Qm⁻¹ * Q⁻¹)⁻¹ * (1 - Qm⁻¹ * Q⁻¹)) -
      (1 - a * (Qm * Q)) * (1 - Qm⁻¹ * Q⁻¹) *
        ((1 - Qj * Q) * (1 - a * (Qj * Q) * b⁻¹) * (1 - a * (Qm * Qj * Q ^ 2)) * (b * Qm * Q)) *
        ((1 - a)⁻¹ * (1 - a)) * ((1 - a * (Qm * Q) * b⁻¹)⁻¹ * (1 - a * (Qm * Q) * b⁻¹)) *
        ((1 - Qm⁻¹ * Q⁻¹)⁻¹ * (1 - Qm⁻¹ * Q⁻¹)) := by ring
  rw [eL, eR, c_a1, c_2, c_3, c_5, c_6, c_1]
  -- Now ONLY atomic inverses `b⁻¹`, `Qm⁻¹`, `Q⁻¹` remain!
  field_simp [hb, hQm, hQ]
  ring

/-- Pointwise `q`-WZ telescoping identity for `₆ϕ₅`. -/
lemma term65_wz_step {a b Q : F} (hb : b ≠ 0) (hQ : Q ≠ 0) (ha1 : 1 - a ≠ 0)
    (m k : ℕ)
    (h1 : 1 - Q ^ (-((m + 1 : ℕ) : ℤ)) ≠ 0)
    (h2 : 1 - a * Q ^ (m + 1) / b ≠ 0)
    (h3 : 1 - a * Q ^ (m + 1 + k) ≠ 0)
    (h4 : 1 - a * Q ^ (m + 1) ≠ 0)
    (h5 : qPoch Q Q k ≠ 0)
    (h6 : qPoch (a * Q / b) Q k ≠ 0)
    (h7 : qPoch (a * Q ^ (m + 1)) Q k ≠ 0)
    (_h8 : 1 - a * Q ^ (m + 1 + k + 1) ≠ 0) :
    term65 a b Q (m + 1) k -
      (1 - a * Q ^ (m + 1)) / (1 - a * Q ^ (m + 1) / b) * term65 a b Q m k =
    G65 a b Q m (k + 1) - G65 a b Q m k := by
  have hQ_shift : qPoch (Q ^ (-((m + 1 : ℕ) : ℤ))) Q (k + 1) =
      (1 - Q ^ (-((m + 1 : ℕ) : ℤ))) * qPoch (Q ^ (-(m : ℤ))) Q k := by
    rw [qPoch_succ']
    congr 2
    rw [← zpow_add_one₀ hQ]
    congr 1; push_cast; ring
  have ha_shift : qPoch (a * Q ^ (m + 1)) Q (k + 1) =
      (1 - a * Q ^ (m + 1)) * qPoch (a * Q ^ (m + 2)) Q k := by
    rw [qPoch_succ']
    congr 2; ring
  have ha_succ : qPoch (a * Q ^ (m + 1)) Q (k + 1) =
      qPoch (a * Q ^ (m + 1)) Q k * (1 - a * Q ^ (m + 1 + k)) := by
    rw [qPoch_succ]
    congr 2; ring
  have ha_succ2 : qPoch (a * Q ^ (m + 2)) Q k * (1 - a * Q ^ (m + 1)) =
      qPoch (a * Q ^ (m + 1)) Q k * (1 - a * Q ^ (m + 1 + k)) := by
    rw [mul_comm, ← ha_shift, ha_succ]
  cases k with
  | zero =>
    unfold term65 G65
    simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self, qPoch_zero, qPoch_one, pow_zero,
      pow_one, mul_zero, mul_one, one_mul, Nat.zero_sub, Nat.zero_div, sub_zero, div_one, inv_one]
    rw [zpow_neg, zpow_natCast] at h1 ⊢
    have c_a1 : (1 - a) * (1 - a)⁻¹ = 1 := mul_inv_cancel₀ ha1
    have c_4 : (1 - a * Q ^ (m + 1)) * (1 - a * Q ^ (m + 1))⁻¹ = 1 := mul_inv_cancel₀ h4
    have c_1 : (1 - (Q ^ (m + 1))⁻¹) * (1 - (Q ^ (m + 1))⁻¹)⁻¹ = 1 := mul_inv_cancel₀ h1
    apply mul_right_cancel₀ h2
    simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_one, mul_one, one_mul] at c_a1 c_4 c_1 ⊢
    have c_2 : (1 - a * Q ^ (m + 1) * b⁻¹)⁻¹ * (1 - a * Q ^ (m + 1) * b⁻¹) = 1 := by
      simpa [div_eq_mul_inv] using inv_mul_cancel₀ h2
    have hL : ((1 - a) * (1 - a)⁻¹ - (1 - a * Q ^ (m + 1)) * (1 - a * Q ^ (m + 1) * b⁻¹)⁻¹ *
        ((1 - a) * (1 - a)⁻¹)) * (1 - a * Q ^ (m + 1) * b⁻¹) =
        ((1 - a) * (1 - a)⁻¹) * (1 - a * Q ^ (m + 1) * b⁻¹) -
        (1 - a * Q ^ (m + 1)) * ((1 - a) * (1 - a)⁻¹) *
          ((1 - a * Q ^ (m + 1) * b⁻¹)⁻¹ * (1 - a * Q ^ (m + 1) * b⁻¹)) := by ring
    have hR : (-1 * (1 - a * Q ^ (m + 1)) * ((1 - a)⁻¹ * (1 - a * Q ^ (m + 1) * b⁻¹)⁻¹) *
        ((1 - a) * (1 - b) * (1 - (Q ^ (m + 1))⁻¹)) *
        ((1 - a * Q ^ (m + 1))⁻¹ * (1 - (Q ^ (m + 1))⁻¹)⁻¹) * (a * Q ^ (m + 1) * b⁻¹)) *
        (1 - a * Q ^ (m + 1) * b⁻¹) =
        -((1 - b) * (a * Q ^ (m + 1) * b⁻¹)) *
        ((1 - a) * (1 - a)⁻¹) * ((1 - a * Q ^ (m + 1)) * (1 - a * Q ^ (m + 1))⁻¹) *
        ((1 - (Q ^ (m + 1))⁻¹) * (1 - (Q ^ (m + 1))⁻¹)⁻¹) *
        ((1 - a * Q ^ (m + 1) * b⁻¹)⁻¹ * (1 - a * Q ^ (m + 1) * b⁻¹)) := by ring
    rw [hL, hR, c_a1, c_4, c_1, c_2]
    field_simp [hb]
    ring
  | succ j =>
    have hj1 : qPoch Q Q (j + 1) = qPoch Q Q j * (1 - Q ^ (j + 1)) := by
      rw [qPoch_succ]; congr 2; ring
    have hj2 : qPoch (a * Q / b) Q (j + 1) = qPoch (a * Q / b) Q j * (1 - a * Q ^ (j + 1) / b) := by
      rw [qPoch_succ]; congr 2; ring
    have hjQ_ne : qPoch Q Q j ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hj1; exact h5 hj1
    have hjb_ne : qPoch (a * Q / b) Q j ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hj2; exact h6 hj2
    have hjQ1_ne : 1 - Q ^ (j + 1) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hj1; exact h5 hj1
    have hjb1_ne : 1 - a * Q ^ (j + 1) / b ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hj2; exact h6 hj2
    unfold term65 G65
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h_a_j2 : qPoch a Q (j + 2) = qPoch a Q (j + 1) * (1 - a * Q ^ (j + 1)) := qPoch_succ _ _ _
    have h_b_j2 : qPoch b Q (j + 2) = qPoch b Q (j + 1) * (1 - b * Q ^ (j + 1)) := qPoch_succ _ _ _
    have h_Q_j2 : qPoch (Q ^ (-((m + 1 : ℕ) : ℤ))) Q (j + 2) =
        (1 - Q ^ (-((m + 1 : ℕ) : ℤ))) * qPoch (Q ^ (-(m : ℤ))) Q (j + 1) := hQ_shift
    have h_Q_j1 : qPoch (Q ^ (-((m + 1 : ℕ) : ℤ))) Q (j + 1) =
        (1 - Q ^ (-((m + 1 : ℕ) : ℤ))) * qPoch (Q ^ (-(m : ℤ))) Q j := by
      rw [qPoch_succ']; congr 2
      rw [← zpow_add_one₀ hQ]; congr 1; push_cast; ring
    have h_Qm_j1 : qPoch (Q ^ (-(m : ℤ))) Q (j + 1) =
        qPoch (Q ^ (-(m : ℤ))) Q j * (1 - Q ^ (-(m : ℤ)) * Q ^ j) := qPoch_succ _ _ _
    have h_aQm1_j2 : qPoch (a * Q ^ (m + 1)) Q (j + 2) =
        qPoch (a * Q ^ (m + 1)) Q (j + 1) * (1 - a * Q ^ (m + 1 + (j + 1))) := ha_succ
    have h_aQm2_j1 : qPoch (a * Q ^ (m + 2)) Q (j + 1) =
        qPoch (a * Q ^ (m + 1)) Q (j + 1) * (1 - a * Q ^ (m + 1 + (j + 1))) /
        (1 - a * Q ^ (m + 1)) := by
      rw [eq_div_iff h4]; exact ha_succ2
    have htri : (j + 1 + 1) * (j + 1) / 2 = (j + 1) * j / 2 + (j + 1) := by
      simpa using tri_succ_aux (j + 1)
    rw [h_a_j2, h_b_j2, h_Q_j2, h_Q_j1, h_Qm_j1, h_aQm1_j2, h_aQm2_j1, hj1, hj2, htri]
    have hpow_z : Q ^ (-(m : ℤ)) * Q ^ j = Q ^ j / Q ^ m := by
      rw [zpow_neg, zpow_natCast, inv_mul_eq_div]
    rw [hpow_z]
    rw [zpow_neg, zpow_natCast] at h1 ⊢
    have hQm_ne : Q ^ m ≠ 0 := pow_ne_zero m hQ
    have hpow_tri : Q ^ ((j + 1) * j / 2 + (j + 1)) = Q ^ ((j + 1) * j / 2) * Q ^ (j + 1) :=
      pow_add Q _ _
    have hpow_m2 : (a * Q ^ (m + 1 + 1) / b) ^ (j + 1) =
        (a * Q ^ (m + 1) / b) ^ (j + 1) * Q ^ (j + 1) := by
      rw [← mul_pow]; congr 1; ring
    have hpow_j2 : (a * Q ^ (m + 1) / b) ^ (j + 1 + 1) =
        (a * Q ^ (m + 1) / b) ^ (j + 1) * (a * Q ^ (m + 1) / b) := pow_succ _ _
    have hpow_neg1 : (-1 : F) ^ (j + 1 + 1) = -((-1 : F) ^ (j + 1)) := by
      rw [pow_succ]; ring
    rw [hpow_tri, hpow_m2, hpow_j2, hpow_neg1]
    have hpow_m1 : Q ^ (m + 1) = Q ^ m * Q := pow_succ Q m
    have hpow_mj : Q ^ (m + 1 + (j + 1)) = Q ^ m * Q ^ j * Q ^ 2 := by ring
    have hpow_2j : Q ^ (2 * (j + 1)) = Q ^ j * Q ^ j * Q ^ 2 := by ring
    have hpow_j1 : Q ^ (j + 1) = Q ^ j * Q := pow_succ Q j
    rw [hpow_m1] at h1 h2 h4 ⊢
    rw [hpow_mj] at h3 ⊢
    rw [hpow_j1] at hjQ1_ne hjb1_ne ⊢
    rw [hpow_2j]
    have halg := term65_wz_alg hb hQ ha1 hQm_ne h1 h2 h3 h4 hjQ1_ne hjb1_ne
    generalize qPoch a Q (j + 1) = pA
    generalize qPoch b Q (j + 1) = pB
    generalize qPoch (Q ^ (-(m : ℤ))) Q j = pQm
    generalize qPoch Q Q j = pQ
    generalize qPoch (a * Q / b) Q j = pAb
    generalize qPoch (a * (Q ^ m * Q)) Q (j + 1) = pAm
    generalize (-1 : F) ^ (j + 1) = X1
    generalize (a * (Q ^ m * Q) / b) ^ (j + 1) = X2
    generalize Q ^ ((j + 1) * j / 2) = X3
    set C := X1 * (pA * pB * pQm) / (pQ * pAb * pAm) * X2 * X3
    have hL : X1 * (1 - a * (Q ^ j * Q ^ j * Q ^ 2)) / (1 - a) *
        (pA * pB * ((1 - (Q ^ m * Q)⁻¹) * pQm)) /
        (pQ * (1 - Q ^ j * Q) * (pAb * (1 - a * (Q ^ j * Q) / b)) *
          (pAm * (1 - a * (Q ^ m * Q ^ j * Q ^ 2)) / (1 - a * (Q ^ m * Q)))) *
        (X2 * (Q ^ j * Q)) * X3 -
      (1 - a * (Q ^ m * Q)) / (1 - a * (Q ^ m * Q) / b) *
        (X1 * (1 - a * (Q ^ j * Q ^ j * Q ^ 2)) / (1 - a) *
          (pA * pB * (pQm * (1 - Q ^ j / Q ^ m))) /
          (pQ * (1 - Q ^ j * Q) * (pAb * (1 - a * (Q ^ j * Q) / b)) * pAm) *
          X2 * X3) =
      C * ((1 - a * (Q ^ j * Q ^ j * Q ^ 2)) / (1 - a) * (1 - (Q ^ m * Q)⁻¹) /
        ((1 - Q ^ j * Q) * (1 - a * (Q ^ j * Q) / b) * ((1 - a * (Q ^ m * Q ^ j * Q ^ 2)) / (1 - a * (Q ^ m * Q)))) *
        (Q ^ j * Q) -
      (1 - a * (Q ^ m * Q)) / (1 - a * (Q ^ m * Q) / b) *
        ((1 - a * (Q ^ j * Q ^ j * Q ^ 2)) / (1 - a) * (1 - Q ^ j / Q ^ m) /
          ((1 - Q ^ j * Q) * (1 - a * (Q ^ j * Q) / b)))) := by
      dsimp only [C]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    have hR : -X1 * (1 - a * (Q ^ m * Q)) / ((1 - a) * (1 - a * (Q ^ m * Q) / b)) *
        (pA * (1 - a * (Q ^ j * Q)) * (pB * (1 - b * (Q ^ j * Q))) *
          ((1 - (Q ^ m * Q)⁻¹) * (pQm * (1 - Q ^ j / Q ^ m)))) /
        (pQ * (1 - Q ^ j * Q) * (pAb * (1 - a * (Q ^ j * Q) / b)) *
          (pAm * (1 - a * (Q ^ m * Q ^ j * Q ^ 2))) * (1 - (Q ^ m * Q)⁻¹)) *
        (X2 * (a * (Q ^ m * Q) / b)) * (X3 * (Q ^ j * Q)) -
      X1 * (1 - a * (Q ^ m * Q)) / ((1 - a) * (1 - a * (Q ^ m * Q) / b)) *
        (pA * pB * ((1 - (Q ^ m * Q)⁻¹) * pQm)) /
        (pQ * pAb * pAm * (1 - (Q ^ m * Q)⁻¹)) * X2 * X3 =
      C * (-(1 - a * (Q ^ m * Q)) / ((1 - a) * (1 - a * (Q ^ m * Q) / b)) *
        ((1 - a * (Q ^ j * Q)) * (1 - b * (Q ^ j * Q)) * ((1 - (Q ^ m * Q)⁻¹) * (1 - Q ^ j / Q ^ m))) /
        ((1 - Q ^ j * Q) * (1 - a * (Q ^ j * Q) / b) * (1 - a * (Q ^ m * Q ^ j * Q ^ 2)) * (1 - (Q ^ m * Q)⁻¹)) *
        (a * (Q ^ m * Q) / b) * (Q ^ j * Q) -
      (1 - a * (Q ^ m * Q)) / ((1 - a) * (1 - a * (Q ^ m * Q) / b)) *
        (1 - (Q ^ m * Q)⁻¹) / (1 - (Q ^ m * Q)⁻¹)) := by
      dsimp only [C]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [hL, hR, halg]

/-- Terminating very-well-poised `₆ϕ₅` summation:
`∑_{k=0}^m term65 a b Q m k = rhs65 a b Q m`. -/
theorem terminating_6phi5 {a b Q : F} (hb : b ≠ 0) (hQ : Q ≠ 0) (ha1 : 1 - a ≠ 0) (m : ℕ)
    (hQ_ne : ∀ j, 1 ≤ j → j ≤ m → 1 - Q ^ j ≠ 0)
    (hb_ne : ∀ j, 1 ≤ j → j ≤ m → 1 - a * Q ^ j / b ≠ 0)
    (ha_ne : ∀ j, 1 ≤ j → j ≤ 2 * m + 1 → 1 - a * Q ^ j ≠ 0) :
    ∑ k ∈ range (m + 1), term65 a b Q m k = rhs65 a b Q m := by
  induction m with
  | zero =>
    simp [term65, rhs65, div_self ha1]
  | succ m ih =>
    have ih' : ∑ k ∈ range (m + 1), term65 a b Q m k = rhs65 a b Q m :=
      ih (fun j hj1 hj2 => hQ_ne j hj1 (by omega))
         (fun j hj1 hj2 => hb_ne j hj1 (by omega))
         (fun j hj1 hj2 => ha_ne j hj1 (by omega))
    have hrhs : rhs65 a b Q (m + 1) =
        (1 - a * Q ^ (m + 1)) / (1 - a * Q ^ (m + 1) / b) * rhs65 a b Q m := by
      unfold rhs65
      rw [qPoch_succ, qPoch_succ]
      have h1 : a * Q * Q ^ m = a * Q ^ (m + 1) := by ring
      have h2 : a * Q / b * Q ^ m = a * Q ^ (m + 1) / b := by ring
      rw [h1, h2]
      rw [div_mul_div_comm, mul_comm (1 - a * Q ^ (m + 1)), mul_comm (1 - a * Q ^ (m + 1) / b)]
    rw [hrhs, ← ih', mul_sum]
    have hext : ∑ k ∈ range (m + 1),
        (1 - a * Q ^ (m + 1)) / (1 - a * Q ^ (m + 1) / b) * term65 a b Q m k =
        ∑ k ∈ range (m + 2),
        (1 - a * Q ^ (m + 1)) / (1 - a * Q ^ (m + 1) / b) * term65 a b Q m k := by
      rw [sum_range_succ _ (m + 1), term65_eq_zero_of_gt hQ (Nat.lt_succ_self m), mul_zero,
        add_zero]
    rw [hext, ← sub_eq_zero, ← sum_sub_distrib]
    have hstep : ∀ k ∈ range (m + 2),
        term65 a b Q (m + 1) k -
          (1 - a * Q ^ (m + 1)) / (1 - a * Q ^ (m + 1) / b) * term65 a b Q m k =
        G65 a b Q m (k + 1) - G65 a b Q m k := by
      intro k hk
      rw [mem_range] at hk
      refine term65_wz_step hb hQ ha1 m k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [zpow_neg, zpow_natCast]
        intro hz
        have hpow1 : Q ^ (m + 1) = 1 := inv_eq_one.mp (sub_eq_zero.mp hz).symm
        exact hQ_ne (m + 1) (by omega) le_rfl (by rw [hpow1, sub_self])
      · exact hb_ne (m + 1) (by omega) le_rfl
      · exact ha_ne (m + 1 + k) (by omega) (by omega)
      · exact ha_ne (m + 1) (by omega) (by omega)
      · unfold qPoch
        refine prod_ne_zero_iff.mpr fun j hj => ?_
        rw [mem_range] at hj
        have : Q * Q ^ j = Q ^ (j + 1) := by ring
        rw [this]
        exact hQ_ne (j + 1) (by omega) (by omega)
      · unfold qPoch
        refine prod_ne_zero_iff.mpr fun j hj => ?_
        rw [mem_range] at hj
        have : a * Q / b * Q ^ j = a * Q ^ (j + 1) / b := by ring
        rw [this]
        exact hb_ne (j + 1) (by omega) (by omega)
      · unfold qPoch
        refine prod_ne_zero_iff.mpr fun j hj => ?_
        rw [mem_range] at hj
        have : a * Q ^ (m + 1) * Q ^ j = a * Q ^ (m + 1 + j) := by ring
        rw [this]
        exact ha_ne (m + 1 + j) (by omega) (by omega)
      · exact ha_ne (m + 1 + k + 1) (by omega) (by omega)
    rw [sum_congr rfl hstep, sum_range_sub (G65 a b Q m) (m + 2)]
    rw [G65_eq_zero_of_gt hQ (Nat.lt_succ_self (m + 1))]
    simp [G65]

end Terminating6Phi5

section TerminatingQuadSum

variable {F : Type*} [Field F]

/-- The `s`-th summand of `S(A, M; q)` from Lemma 3.1. -/
def termS (A q : F) (M s : ℕ) : F :=
  (-1) ^ s * (1 - A * q ^ (6 * s)) / (1 - A) *
    (qPoch A (q ^ 2) s * qPoch (q ^ (2 + 2 * M)) (q ^ 2) s * qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) s) /
    (qPoch (q ^ 4) (q ^ 4) s * qPoch (A * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) s *
      qPoch (A * q ^ (4 + 2 * M)) (q ^ 4) s) *
    q ^ (3 * s * s) * (A / q) ^ s

/-- The sum `S(A, M; q)` from Lemma 3.1. -/
def quadSum (A q : F) (M : ℕ) : F :=
  ∑ s ∈ range (M + 1), termS A q M s

/-- Closed-form right-hand side of Lemma 3.1:
`(A * q^(2*M); q^(-4))_r / (A * q^(2 - 2*M); q^4)_r` where `r = (M + 1) / 2`. -/
def rhsS (A q : F) (M : ℕ) : F :=
  qPoch (A * q ^ (2 * M)) ((q ^ 4)⁻¹) ((M + 1) / 2) /
    qPoch (A * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) ((M + 1) / 2)

/-- The 1-line `q`-WZ companion function for the shift `(A, M) ↦ (A * q^2, M - 1)`. -/
def GS (A q : F) (M s : ℕ) : F :=
  if s = 0 then 0
  else
    -(1 - q ^ (4 * s)) * (1 - A * q ^ (2 * M + 4 * s)) /
      ((1 - A * q ^ (6 * s)) * (1 - q ^ (2 * M + 2 * s))) *
      termS A q M s

lemma termS_eq_zero_of_gt {A q : F} (hq : q ≠ 0) {M s : ℕ} (hs : M < s) :
    termS A q M s = 0 := by
  unfold termS
  have h0 : qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) s = 0 := by
    refine qPoch_eq_zero_of_exists ⟨M, hs, ?_⟩
    rw [zpow_neg, zpow_natCast, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero (2 * M) hq)]
  rw [h0]
  simp

lemma GS_eq_zero_of_gt {A q : F} (hq : q ≠ 0) {M s : ℕ} (hs : M < s) :
    GS A q M s = 0 := by
  unfold GS
  split_ifs
  · rfl
  · rw [termS_eq_zero_of_gt hq hs, mul_zero]

/-- The RHS of Lemma 3.1 satisfies the exact 1-step recurrence
`rhsS A q (M + 1) = (1 - A q^2) / (1 - A q^(2 - 2(M+1))) * rhsS (A q^2) q M`. -/
lemma rhsS_recurrence {A q : F} (hq : q ≠ 0) (M : ℕ)
    (hden : 1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) ≠ 0)
    (hden1 : qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) ((M + 1 + 1) / 2) ≠ 0)
    (hden2 : qPoch (A * q ^ 2 * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) ((M + 1) / 2) ≠ 0) :
    rhsS A q (M + 1) =
      (1 - A * q ^ 2) / (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) * rhsS (A * q ^ 2) q M := by
  unfold rhsS
  rcases Nat.even_or_odd' M with ⟨m, rfl | rfl⟩
  · have hr1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hr2 : (2 * m + 1) / 2 = m := by omega
    rw [hr1, hr2]
    have hnum : qPoch (A * q ^ (2 * (2 * m + 1))) (q ^ 4)⁻¹ (m + 1) =
        qPoch (A * q ^ 2 * q ^ (2 * (2 * m))) (q ^ 4)⁻¹ m * (1 - A * q ^ 2) := by
      have heq : A * q ^ (2 * (2 * m + 1)) = A * q ^ 2 * q ^ (2 * (2 * m)) := by ring
      rw [heq, qPoch_succ]
      congr 2
      rw [inv_pow]
      field_simp [hq]
      ring
    have hden' : qPoch (A * q ^ (2 - ((2 * (2 * m + 1) : ℕ) : ℤ))) (q ^ 4) (m + 1) =
        (1 - A * q ^ (2 - ((2 * (2 * m + 1) : ℕ) : ℤ))) *
        qPoch (A * q ^ 2 * q ^ (2 - ((2 * (2 * m) : ℕ) : ℤ))) (q ^ 4) m := by
      rw [qPoch_succ']
      congr 2
      rw [mul_assoc, ← zpow_natCast q 4, ← zpow_add₀ hq, mul_assoc, ← zpow_natCast q 2,
        ← zpow_add₀ hq]
      congr 2; push_cast; ring
    rw [hnum, hden', div_mul_div_comm, mul_comm (1 - A * q ^ 2)]
  · have hr1 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    have hr2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hr1] at hden1 ⊢
    rw [hr2] at hden2 ⊢
    have hnum : qPoch (A * q ^ (2 * (2 * m + 1 + 1))) (q ^ 4)⁻¹ (m + 1) =
        qPoch (A * q ^ 2 * q ^ (2 * (2 * m + 1))) (q ^ 4)⁻¹ (m + 1) := by
      congr 1; ring
    have hden1' : qPoch (A * q ^ (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ))) (q ^ 4) (m + 2) =
        (1 - A * q ^ (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ))) *
        qPoch (A * q ^ 2 * q ^ (2 - ((2 * (2 * m + 1) : ℕ) : ℤ))) (q ^ 4) (m + 1) := by
      rw [qPoch_succ']
      congr 2
      rw [mul_assoc, ← zpow_natCast q 4, ← zpow_add₀ hq, mul_assoc, ← zpow_natCast q 2,
        ← zpow_add₀ hq]
      congr 2; push_cast; ring
    have hden2' : qPoch (A * q ^ (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ))) (q ^ 4) (m + 2) =
        qPoch (A * q ^ (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ))) (q ^ 4) (m + 1) * (1 - A * q ^ 2) := by
      rw [qPoch_succ]
      congr 2
      rw [mul_assoc, ← pow_mul, ← zpow_natCast q (4 * (m + 1)), ← zpow_add₀ hq]
      have hexp : (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ)) + (4 * (m + 1) : ℕ) = (2 : ℕ) := by
        push_cast; ring
      rw [hexp, zpow_natCast]
    have hrel : (1 - A * q ^ (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ))) *
        qPoch (A * q ^ 2 * q ^ (2 - ((2 * (2 * m + 1) : ℕ) : ℤ))) (q ^ 4) (m + 1) =
        qPoch (A * q ^ (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ))) (q ^ 4) (m + 1) * (1 - A * q ^ 2) :=
      hden1'.symm.trans hden2'
    rw [hnum]
    set N := qPoch (A * q ^ 2 * q ^ (2 * (2 * m + 1))) (q ^ 4)⁻¹ (m + 1)
    set D1 := qPoch (A * q ^ (2 - ((2 * (2 * m + 1 + 1) : ℕ) : ℤ))) (q ^ 4) (m + 1)
    set D2 := qPoch (A * q ^ 2 * q ^ (2 - ((2 * (2 * m + 1) : ℕ) : ℤ))) (q ^ 4) (m + 1)
    field_simp [hden, hden1, hden2]
    linear_combination N * hrel

private lemma termS_wz_zero_alg {A q u : F} (hq : q ≠ 0) (hu : u ≠ 0)
    (hA1 : 1 - A ≠ 0) (hA2 : 1 - A * q ^ 2 ≠ 0)
    (hden0 : 1 - A * (q ^ 2 / u) ≠ 0)
    (h61 : 1 - A * q ^ 6 ≠ 0)
    (hM21 : 1 - u * q ^ 2 ≠ 0)
    (hq41 : 1 - q ^ 4 ≠ 0)
    (hD2 : 1 - A * (u * q ^ 4) ≠ 0) :
    (1 - A) / (1 - A) - (1 - A * q ^ 2) / (1 - A * (q ^ 2 / u)) * ((1 - A * q ^ 2) / (1 - A * q ^ 2)) =
    -(1 - q ^ 4) * (1 - A * (u * q ^ 4)) / ((1 - A * q ^ 6) * (1 - u * q ^ 2)) *
      ((1 - A) / (1 - A) *
        (-(1 - A * q ^ 6) / (1 - A) *
         ((1 - A) * (1 - u * q ^ 2) * (1 - u⁻¹)) /
         ((1 - q ^ 4) * (1 - A * (q ^ 2 / u)) * (1 - A * (u * q ^ 4))) *
         q ^ 3 * (A / q))) := by
  rw [div_self hA1, div_self hA2, mul_one, one_mul]
  have hRHS : -(1 - q ^ 4) * (1 - A * (u * q ^ 4)) / ((1 - A * q ^ 6) * (1 - u * q ^ 2)) *
      (-(1 - A * q ^ 6) / (1 - A) *
        ((1 - A) * (1 - u * q ^ 2) * (1 - u⁻¹)) /
        ((1 - q ^ 4) * (1 - A * (q ^ 2 / u)) * (1 - A * (u * q ^ 4))) *
        q ^ 3 * (A / q)) =
      (1 - u⁻¹) * (q ^ 2 * A) / (1 - A * (q ^ 2 / u)) := by
    have c1 : (1 - q ^ 4) * (1 - q ^ 4)⁻¹ = 1 := mul_inv_cancel₀ hq41
    have c2 : (1 - A * (u * q ^ 4)) * (1 - A * (u * q ^ 4))⁻¹ = 1 := mul_inv_cancel₀ hD2
    have c3 : (1 - A * q ^ 6) * (1 - A * q ^ 6)⁻¹ = 1 := mul_inv_cancel₀ h61
    have c4 : (1 - u * q ^ 2) * (1 - u * q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hM21
    have c5 : (1 - A) * (1 - A)⁻¹ = 1 := mul_inv_cancel₀ hA1
    have c6 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    calc -(1 - q ^ 4) * (1 - A * (u * q ^ 4)) * ((1 - A * q ^ 6)⁻¹ * (1 - u * q ^ 2)⁻¹) *
          (-(1 - A * q ^ 6) * (1 - A)⁻¹ *
            ((1 - A) * (1 - u * q ^ 2) * (1 - u⁻¹)) *
            ((1 - q ^ 4)⁻¹ * (1 - A * (q ^ 2 * u⁻¹))⁻¹ * (1 - A * (u * q ^ 4))⁻¹) *
            q ^ 3 * (A * q⁻¹))
        = ((1 - q ^ 4) * (1 - q ^ 4)⁻¹) * ((1 - A * (u * q ^ 4)) * (1 - A * (u * q ^ 4))⁻¹) *
          ((1 - A * q ^ 6) * (1 - A * q ^ 6)⁻¹) * ((1 - u * q ^ 2) * (1 - u * q ^ 2)⁻¹) *
          ((1 - A) * (1 - A)⁻¹) * (q * q⁻¹) * ((1 - u⁻¹) * (q ^ 2 * A) * (1 - A * (q ^ 2 * u⁻¹))⁻¹) := by ring
      _ = (1 - u⁻¹) * (q ^ 2 * A) * (1 - A * (q ^ 2 * u⁻¹))⁻¹ := by rw [c1, c2, c3, c4, c5, c6]; ring
  rw [hRHS]
  apply mul_right_cancel₀ hden0
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden0, div_mul_cancel₀ _ hden0]
  rw [div_eq_mul_inv]
  ring

private lemma termS_wz_succ_alg {A q u v : F} (hq : q ≠ 0) (hu : u ≠ 0)
    (h6s : 1 - A * (v * v * v * q ^ 6) ≠ 0)
    (h6s1 : 1 - A * (v * v * v * q ^ 12) ≠ 0)
    (hM2s : 1 - u * v * q ^ 4 ≠ 0)
    (hM2s1 : 1 - u * v * q ^ 6 ≠ 0)
    (hq4_s1 : 1 - v * v * q ^ 8 ≠ 0)
    (hD1 : 1 - A * (q ^ 2 / (u * q ^ 2)) * (v * v * q ^ 4) ≠ 0)
    (hD2 : 1 - A * (u * q ^ 6) * (v * v * q ^ 4) ≠ 0)
    (hN0 : 1 - (u * q ^ 2)⁻¹ ≠ 0) :
    1 - ((1 - A * (v * v * v * q ^ 8)) / (1 - A * (v * v * v * q ^ 6)) *
         (1 - A * (v * q ^ 2)) / (1 - A * (q ^ 2 / (u * q ^ 2)) * (v * v * q ^ 4)) *
         ((1 - u * q ^ 2) / (1 - u * v * q ^ 4)) *
         ((1 - u⁻¹ * v) / (1 - (u * q ^ 2)⁻¹)) * (v * q ^ 2)) =
    -(1 - v * v * q ^ 8) * (1 - A * (u * v * v * q ^ 10)) /
      ((1 - A * (v * v * v * q ^ 12)) * (1 - u * v * q ^ 6)) *
      (-(1 - A * (v * v * v * q ^ 12)) / (1 - A * (v * v * v * q ^ 6)) *
       ((1 - A * (v * q ^ 2)) * (1 - u * q ^ 4 * (v * q ^ 2)) * (1 - (u * q ^ 2)⁻¹ * (v * q ^ 2))) /
       ((1 - v * v * q ^ 8) * (1 - A * (q ^ 2 / (u * q ^ 2)) * (v * v * q ^ 4)) *
        (1 - A * (u * q ^ 6) * (v * v * q ^ 4))) *
       (v * v * v * q ^ 9) * (A / q)) -
    -(1 - v * v * q ^ 4) * (1 - A * (u * v * v * q ^ 6)) /
      ((1 - A * (v * v * v * q ^ 6)) * (1 - u * v * q ^ 4)) := by
  have e_uq : q ^ 2 / (u * q ^ 2) = u⁻¹ := by
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    rw [div_eq_mul_inv, mul_inv, show q ^ 2 * (u⁻¹ * (q ^ 2)⁻¹) = u⁻¹ * (q ^ 2 * (q ^ 2)⁻¹) by ring,
      mul_inv_cancel₀ hq2, mul_one]
  have e_inv : (u * q ^ 2)⁻¹ * (v * q ^ 2) = u⁻¹ * v := by
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    rw [mul_inv, show u⁻¹ * (q ^ 2)⁻¹ * (v * q ^ 2) = u⁻¹ * v * ((q ^ 2)⁻¹ * q ^ 2) by ring,
      inv_mul_cancel₀ hq2, mul_one]
  have e_M2s1 : 1 - u * q ^ 4 * (v * q ^ 2) = 1 - u * v * q ^ 6 := by ring
  have e_D2 : 1 - A * (u * q ^ 6) * (v * v * q ^ 4) = 1 - A * (u * v * v * q ^ 10) := by ring
  have e_N0 : (1 - u * q ^ 2) / (1 - (u * q ^ 2)⁻¹) = -(u * q ^ 2) := by
    apply mul_right_cancel₀ hN0
    rw [div_mul_cancel₀ _ hN0, mul_sub, mul_one, neg_mul,
      mul_inv_cancel₀ (mul_ne_zero hu (pow_ne_zero 2 hq))]
    ring
  rw [e_uq] at hD1 ⊢
  rw [e_inv, e_M2s1, e_D2]
  rw [e_D2] at hD2
  have hLHS : 1 - ((1 - A * (v * v * v * q ^ 8)) / (1 - A * (v * v * v * q ^ 6)) *
        (1 - A * (v * q ^ 2)) / (1 - A * u⁻¹ * (v * v * q ^ 4)) *
        ((1 - u * q ^ 2) / (1 - u * v * q ^ 4)) *
        ((1 - u⁻¹ * v) / (1 - (u * q ^ 2)⁻¹)) * (v * q ^ 2)) =
      1 + ((1 - A * (v * v * v * q ^ 8)) * (1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (u * v * q ^ 4)) /
        ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4)) := by
    have e_N0' : (1 - u * q ^ 2) * (1 - u⁻¹ * (q ^ 2)⁻¹)⁻¹ = -(u * q ^ 2) := by
      have := e_N0
      rw [div_eq_mul_inv, mul_inv] at this
      exact this
    simp only [div_eq_mul_inv, mul_inv]
    calc 1 - ((1 - A * (v * v * v * q ^ 8)) * (1 - A * (v * v * v * q ^ 6))⁻¹ *
          (1 - A * (v * q ^ 2)) * (1 - A * u⁻¹ * (v * v * q ^ 4))⁻¹ *
          ((1 - u * q ^ 2) * (1 - u * v * q ^ 4)⁻¹) *
          ((1 - u⁻¹ * v) * (1 - u⁻¹ * (q ^ 2)⁻¹)⁻¹) * (v * q ^ 2))
        = 1 - ((1 - u * q ^ 2) * (1 - u⁻¹ * (q ^ 2)⁻¹)⁻¹) *
          ((1 - A * (v * v * v * q ^ 8)) * (1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (v * q ^ 2) *
            ((1 - A * (v * v * v * q ^ 6))⁻¹ * (1 - A * u⁻¹ * (v * v * q ^ 4))⁻¹ * (1 - u * v * q ^ 4)⁻¹)) := by
          ring
      _ = _ := by rw [e_N0']; ring
  have hRHS1 : -(1 - v * v * q ^ 8) * (1 - A * (u * v * v * q ^ 10)) /
        ((1 - A * (v * v * v * q ^ 12)) * (1 - u * v * q ^ 6)) *
        (-(1 - A * (v * v * v * q ^ 12)) / (1 - A * (v * v * v * q ^ 6)) *
         ((1 - A * (v * q ^ 2)) * (1 - u * v * q ^ 6) * (1 - u⁻¹ * v)) /
         ((1 - v * v * q ^ 8) * (1 - A * u⁻¹ * (v * v * q ^ 4)) *
          (1 - A * (u * v * v * q ^ 10))) *
         (v * v * v * q ^ 9) * (A / q)) =
      ((1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (A * v * v * v * q ^ 8)) /
        ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4))) := by
    have c1 : (1 - v * v * q ^ 8) * (1 - v * v * q ^ 8)⁻¹ = 1 := mul_inv_cancel₀ hq4_s1
    have c2 : (1 - A * (u * v * v * q ^ 10)) * (1 - A * (u * v * v * q ^ 10))⁻¹ = 1 := mul_inv_cancel₀ hD2
    have c3 : (1 - A * (v * v * v * q ^ 12)) * (1 - A * (v * v * v * q ^ 12))⁻¹ = 1 := mul_inv_cancel₀ h6s1
    have c4 : (1 - u * v * q ^ 6) * (1 - u * v * q ^ 6)⁻¹ = 1 := mul_inv_cancel₀ hM2s1
    have c5 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    calc -(1 - v * v * q ^ 8) * (1 - A * (u * v * v * q ^ 10)) *
          ((1 - A * (v * v * v * q ^ 12))⁻¹ * (1 - u * v * q ^ 6)⁻¹) *
          (-(1 - A * (v * v * v * q ^ 12)) * (1 - A * (v * v * v * q ^ 6))⁻¹ *
           ((1 - A * (v * q ^ 2)) * (1 - u * v * q ^ 6) * (1 - u⁻¹ * v)) *
           ((1 - v * v * q ^ 8)⁻¹ * (1 - A * u⁻¹ * (v * v * q ^ 4))⁻¹ *
            (1 - A * (u * v * v * q ^ 10))⁻¹) *
           (v * v * v * q ^ 9) * (A * q⁻¹))
        = ((1 - v * v * q ^ 8) * (1 - v * v * q ^ 8)⁻¹) *
          ((1 - A * (u * v * v * q ^ 10)) * (1 - A * (u * v * v * q ^ 10))⁻¹) *
          ((1 - A * (v * v * v * q ^ 12)) * (1 - A * (v * v * v * q ^ 12))⁻¹) *
          ((1 - u * v * q ^ 6) * (1 - u * v * q ^ 6)⁻¹) * (q * q⁻¹) *
          (((1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (A * v * v * v * q ^ 8)) *
            ((1 - A * (v * v * v * q ^ 6))⁻¹ * (1 - A * u⁻¹ * (v * v * q ^ 4))⁻¹)) := by ring
      _ = _ := by rw [c1, c2, c3, c4, c5]; ring
  rw [hLHS, hRHS1]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h6s hD1) hM2s)
  have c6 : (1 - A * (v * v * v * q ^ 6)) * (1 - A * (v * v * v * q ^ 6))⁻¹ = 1 := mul_inv_cancel₀ h6s
  have cM : (1 - u * v * q ^ 4) * (1 - u * v * q ^ 4)⁻¹ = 1 := mul_inv_cancel₀ hM2s
  have h1 : (1 + (1 - A * (v * v * v * q ^ 8)) * (1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (u * v * q ^ 4) /
        ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4))) *
        ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4)) =
      (1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4) +
      (1 - A * (v * v * v * q ^ 8)) * (1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (u * v * q ^ 4) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero h6s hD1) hM2s)]
  have h2 : ((1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (A * v * v * v * q ^ 8) /
        ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4))) -
        -(1 - v * v * q ^ 4) * (1 - A * (u * v * v * q ^ 6)) /
        ((1 - A * (v * v * v * q ^ 6)) * (1 - u * v * q ^ 4))) *
        ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4)) =
      (1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (A * v * v * v * q ^ 8) * (1 - u * v * q ^ 4) +
      (1 - v * v * q ^ 4) * (1 - A * (u * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) := by
    have p1 : (1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (A * v * v * v * q ^ 8) /
          ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4))) *
          ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4)) =
        (1 - A * (v * q ^ 2)) * (1 - u⁻¹ * v) * (A * v * v * v * q ^ 8) * (1 - u * v * q ^ 4) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h6s hD1)]
    have p2 : -(1 - v * v * q ^ 4) * (1 - A * (u * v * v * q ^ 6)) /
          ((1 - A * (v * v * v * q ^ 6)) * (1 - u * v * q ^ 4)) *
          ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4)) =
        -(1 - v * v * q ^ 4) * (1 - A * (u * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) := by
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      calc -(1 - v * v * q ^ 4) * (1 - A * (u * v * v * q ^ 6)) *
            ((1 - A * (v * v * v * q ^ 6))⁻¹ * (1 - u * v * q ^ 4)⁻¹) *
            ((1 - A * (v * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4)) * (1 - u * v * q ^ 4))
          = ((1 - A * (v * v * v * q ^ 6)) * (1 - A * (v * v * v * q ^ 6))⁻¹) *
            ((1 - u * v * q ^ 4) * (1 - u * v * q ^ 4)⁻¹) *
            (-(1 - v * v * q ^ 4) * (1 - A * (u * v * v * q ^ 6)) * (1 - A * u⁻¹ * (v * v * q ^ 4))) := by ring
        _ = _ := by rw [c6, cM]; ring
    rw [sub_mul, p1, p2]; ring
  rw [h1, h2]
  field_simp [hu]
  ring

/-- Pointwise `q`-WZ telescoping step for Lemma 3.1 (`(A, M+1) ↦ (A*q^2, M)`). -/
lemma termS_wz_step {A q : F} (hq : q ≠ 0) (M s : ℕ)
    (hA1 : 1 - A ≠ 0)
    (hA2 : 1 - A * q ^ 2 ≠ 0)
    (hA_den0 : 1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) ≠ 0)
    (h6s : 1 - A * q ^ (6 * s) ≠ 0)
    (h6s1 : 1 - A * q ^ (6 * (s + 1)) ≠ 0)
    (hM0 : 1 - q ^ (2 * (M + 1)) ≠ 0)
    (hM2s : 1 - q ^ (2 * (M + 1) + 2 * s) ≠ 0)
    (hM2s1 : 1 - q ^ (2 * (M + 1) + 2 * (s + 1)) ≠ 0)
    (hq4_s : qPoch (q ^ 4) (q ^ 4) s ≠ 0)
    (hq4_s1 : 1 - q ^ (4 * (s + 1)) ≠ 0)
    (hAd1 : qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) (s + 1) ≠ 0)
    (hAd2 : qPoch (A * q ^ (4 + 2 * (M + 1))) (q ^ 4) (s + 1) ≠ 0) :
    termS A q (M + 1) s -
      (1 - A * q ^ 2) / (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) * termS (A * q ^ 2) q M s =
    GS A q (M + 1) (s + 1) - GS A q (M + 1) s := by
  have hA_sh : qPoch A (q ^ 2) (s + 1) = (1 - A) * qPoch (A * q ^ 2) (q ^ 2) s := qPoch_succ' A (q ^ 2) s
  have hD1_sh : qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) (s + 1) =
      (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) *
      qPoch (A * q ^ 2 * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) s := by
    rw [qPoch_succ']; congr 2
    rw [mul_assoc, ← zpow_natCast q 4, ← zpow_add₀ hq, mul_assoc, ← zpow_natCast q 2,
      ← zpow_add₀ hq]
    congr 2; push_cast; ring
  have hD2_eq : A * q ^ 2 * q ^ (4 + 2 * M) = A * q ^ (4 + 2 * (M + 1)) := by ring
  have hD1_s_ne : qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) s ≠ 0 := by
    intro hz; rw [qPoch_succ, hz, zero_mul] at hAd1; exact hAd1 rfl
  have hD1_last_ne : 1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ s ≠ 0 := by
    intro hz; rw [qPoch_succ, hz, mul_zero] at hAd1; exact hAd1 rfl
  have hD2_s_ne : qPoch (A * q ^ (4 + 2 * (M + 1))) (q ^ 4) s ≠ 0 := by
    intro hz; rw [qPoch_succ, hz, zero_mul] at hAd2; exact hAd2 rfl
  have hD2_last_ne : 1 - A * q ^ (4 + 2 * (M + 1)) * (q ^ 4) ^ s ≠ 0 := by
    intro hz; rw [qPoch_succ, hz, mul_zero] at hAd2; exact hAd2 rfl
  have hS_succ : termS A q (M + 1) (s + 1) =
      termS A q (M + 1) s *
        (-(1 - A * q ^ (6 * (s + 1))) / (1 - A * q ^ (6 * s)) *
         ((1 - A * (q ^ 2) ^ s) * (1 - q ^ (2 + 2 * (M + 1)) * (q ^ 2) ^ s) *
          (1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 2) ^ s)) /
         ((1 - q ^ (4 * (s + 1))) *
          (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ s) *
          (1 - A * q ^ (4 + 2 * (M + 1)) * (q ^ 4) ^ s)) *
         q ^ (6 * s + 3) * (A / q)) := by
    unfold termS
    rw [qPoch_succ A, qPoch_succ (q ^ (2 + 2 * (M + 1))), qPoch_succ (q ^ (-((2 * (M + 1) : ℕ) : ℤ))),
        qPoch_succ (q ^ 4), qPoch_succ (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))),
        qPoch_succ (A * q ^ (4 + 2 * (M + 1)))]
    have hq4_pow : q ^ 4 * (q ^ 4) ^ s = q ^ (4 * (s + 1)) := by ring
    have h3s : 3 * (s + 1) * (s + 1) = 3 * s * s + (6 * s + 3) := by ring
    have hneg1 : (-1 : F) ^ (s + 1) = -((-1 : F) ^ s) := by rw [pow_succ]; ring
    rw [hneg1, hq4_pow, h3s, pow_add q (3 * s * s) (6 * s + 3), pow_succ (A / q)]
    have hc6 : (1 - A * q ^ (6 * s)) * (1 - A * q ^ (6 * s))⁻¹ = 1 := mul_inv_cancel₀ h6s
    generalize qPoch A (q ^ 2) s = p1
    generalize qPoch (q ^ (2 + 2 * (M + 1))) (q ^ 2) s = p2
    generalize qPoch (q ^ (-((2 * (M + 1) : ℕ) : ℤ))) (q ^ 2) s = p3
    generalize qPoch (q ^ 4) (q ^ 4) s = d1
    generalize qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) s = d2
    generalize qPoch (A * q ^ (4 + 2 * (M + 1))) (q ^ 4) s = d3
    generalize (1 - A * q ^ (6 * s)) = c6 at hc6 ⊢
    generalize (1 - A * q ^ (6 * (s + 1))) = c61
    generalize (1 - A) = cA
    generalize (1 - A * (q ^ 2) ^ s) = f1
    generalize (1 - q ^ (2 + 2 * (M + 1)) * (q ^ 2) ^ s) = f2
    generalize (1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 2) ^ s) = f3
    generalize (1 - q ^ (4 * (s + 1))) = g1
    generalize (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ s) = g2
    generalize (1 - A * q ^ (4 + 2 * (M + 1)) * (q ^ 4) ^ s) = g3
    generalize (-1 : F) ^ s = e1
    generalize q ^ (3 * s * s) = e2
    generalize q ^ (6 * s + 3) = e3
    generalize (A / q) ^ s = e4
    generalize (A / q) = e5
    simp only [div_eq_mul_inv, mul_inv]
    calc -e1 * c61 * cA⁻¹ * (p1 * f1 * (p2 * f2) * (p3 * f3)) *
          ((d1⁻¹ * g1⁻¹) * (d2⁻¹ * g2⁻¹) * (d3⁻¹ * g3⁻¹)) * (e2 * e3) * (e4 * e5)
        = 1 * (-e1 * c61 * cA⁻¹ * (p1 * f1 * (p2 * f2) * (p3 * f3)) *
          ((d1⁻¹ * g1⁻¹) * (d2⁻¹ * g2⁻¹) * (d3⁻¹ * g3⁻¹)) * (e2 * e3) * (e4 * e5)) := by ring
      _ = (c6 * c6⁻¹) * (-e1 * c61 * cA⁻¹ * (p1 * f1 * (p2 * f2) * (p3 * f3)) *
          ((d1⁻¹ * g1⁻¹) * (d2⁻¹ * g2⁻¹) * (d3⁻¹ * g3⁻¹)) * (e2 * e3) * (e4 * e5)) := by rw [hc6]
      _ = _ := by ring
  cases s with
  | zero =>
    unfold GS
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
    rw [hS_succ]
    unfold termS
    simp only [qPoch_zero, pow_zero, mul_zero, mul_one, one_mul, div_one, zero_add]
    have h_z1 : q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) = q ^ 2 / q ^ (2 * (M + 1)) := by
      rw [zpow_sub₀ hq, zpow_natCast]; norm_cast
    have h_z2 : q ^ (-((2 * (M + 1) : ℕ) : ℤ)) = (q ^ (2 * (M + 1)))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hpowM : q ^ (2 * (M + 1)) ≠ 0 := pow_ne_zero _ hq
    rw [h_z1] at hA_den0 ⊢
    rw [h_z2]
    simp only [pow_zero, mul_one] at hD2_last_ne
    have hq2M2 : q ^ (2 * (M + 1) + 2 * (0 + 1)) = q ^ (2 * (M + 1)) * q ^ 2 := by ring
    have hq2M4 : q ^ (2 * (M + 1) + 4 * (0 + 1)) = q ^ (2 * (M + 1)) * q ^ 4 := by ring
    have hq42M : q ^ (4 + 2 * (M + 1)) = q ^ (2 * (M + 1)) * q ^ 4 := by ring
    have hq22M : q ^ (2 + 2 * (M + 1)) = q ^ (2 * (M + 1)) * q ^ 2 := by ring
    have hq61 : q ^ (6 * (0 + 1)) = q ^ 6 := by ring
    have hq41 : q ^ (4 * (0 + 1)) = q ^ 4 := by ring
    rw [hq2M2] at hM2s1 ⊢
    rw [hq42M] at hD2_last_ne ⊢
    rw [hq61] at h6s1 ⊢
    rw [hq41] at hq4_s1 ⊢
    rw [hq2M4, hq22M]
    exact termS_wz_zero_alg hq hpowM hA1 hA2 hA_den0 h6s1 hM2s1 hq4_s1 hD2_last_ne
  | succ k =>
    unfold GS
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [hS_succ]
    have hN0_ne : 1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ)) ≠ 0 := by
      intro hz
      rw [zpow_neg, zpow_natCast] at hz
      have h1 : q ^ (2 * (M + 1)) = 1 := inv_eq_one.mp (sub_eq_zero.mp hz).symm
      exact hM0 (by rw [h1, sub_self])
    have hM_rel : (1 - A * q ^ 2) / (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) *
        termS (A * q ^ 2) q M (k + 1) =
        termS A q (M + 1) (k + 1) *
        ((1 - A * q ^ (6 * (k + 1) + 2)) / (1 - A * q ^ (6 * (k + 1))) *
         (1 - A * (q ^ 2) ^ (k + 1)) / (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ (k + 1)) *
         ((1 - q ^ (2 + 2 * M)) / (1 - q ^ (2 * (M + 1) + 2 * (k + 1)))) *
         ((1 - q ^ (-((2 * M : ℕ) : ℤ)) * (q ^ 2) ^ k) / (1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ)))) *
         q ^ (2 * (k + 1))) := by
      unfold termS
      have hA_k1 : qPoch (A * q ^ 2) (q ^ 2) (k + 1) =
          qPoch A (q ^ 2) (k + 1) * (1 - A * (q ^ 2) ^ (k + 1)) / (1 - A) := by
        rw [eq_div_iff hA1, mul_comm, ← hA_sh, qPoch_succ]
      have hP_k1 : qPoch (q ^ (2 + 2 * M)) (q ^ 2) (k + 1) * (1 - q ^ (2 * (M + 1) + 2 * (k + 1))) =
          qPoch (q ^ (2 + 2 * (M + 1))) (q ^ 2) (k + 1) * (1 - q ^ (2 + 2 * M)) := by
        have hL : qPoch (q ^ (2 + 2 * M)) (q ^ 2) (k + 2) =
            qPoch (q ^ (2 + 2 * M)) (q ^ 2) (k + 1) * (1 - q ^ (2 * (M + 1) + 2 * (k + 1))) := by
          rw [qPoch_succ]; congr 2; ring
        have hR : qPoch (q ^ (2 + 2 * M)) (q ^ 2) (k + 2) =
            (1 - q ^ (2 + 2 * M)) * qPoch (q ^ (2 + 2 * (M + 1))) (q ^ 2) (k + 1) := by
          rw [qPoch_succ']; congr 2; ring
        rw [← hL, hR, mul_comm]
      have hN_k1 : qPoch (q ^ (-((2 * (M + 1) : ℕ) : ℤ))) (q ^ 2) (k + 1) =
          (1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ))) * qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) k := by
        rw [qPoch_succ']; congr 2
        rw [← zpow_natCast q 2, ← zpow_add₀ hq]; congr 1; push_cast; ring
      have hN_k1' : qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) (k + 1) =
          qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) k * (1 - q ^ (-((2 * M : ℕ) : ℤ)) * (q ^ 2) ^ k) :=
        qPoch_succ _ _ k
      have hD1_k1 : qPoch (A * q ^ 2 * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) (k + 1) =
          qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) (k + 1) *
            (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ (k + 1)) /
            (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) := by
        rw [eq_div_iff hA_den0, mul_comm, ← hD1_sh, qPoch_succ]
      rw [hD2_eq, hA_k1, hD1_k1, hN_k1, hN_k1']
      have hP_div : qPoch (q ^ (2 + 2 * M)) (q ^ 2) (k + 1) =
          qPoch (q ^ (2 + 2 * (M + 1))) (q ^ 2) (k + 1) * (1 - q ^ (2 + 2 * M)) /
            (1 - q ^ (2 * (M + 1) + 2 * (k + 1))) := by
        rw [eq_div_iff hM2s]; exact hP_k1
      rw [hP_div]
      have h6k2 : A * q ^ 2 * q ^ (6 * (k + 1)) = A * q ^ (6 * (k + 1) + 2) := by ring
      have hAq : (A * q ^ 2 / q) ^ (k + 1) = (A / q) ^ (k + 1) * q ^ (2 * (k + 1)) := by
        rw [pow_mul, ← mul_pow]; congr 1; ring
      rw [h6k2, hAq]
      have hc1 : (1 - A * q ^ 2) * (1 - A * q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hA2
      have hc2 : (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) *
          (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)))⁻¹ = 1 := mul_inv_cancel₀ hA_den0
      have hc3 : (1 - A * q ^ (6 * (k + 1))) * (1 - A * q ^ (6 * (k + 1)))⁻¹ = 1 := mul_inv_cancel₀ h6s
      have hc4 : (1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ))) *
          (1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ)))⁻¹ = 1 := mul_inv_cancel₀ hN0_ne
      generalize qPoch A (q ^ 2) (k + 1) = p1
      generalize qPoch (q ^ (2 + 2 * (M + 1))) (q ^ 2) (k + 1) = p2
      generalize qPoch (q ^ (-((2 * M : ℕ) : ℤ))) (q ^ 2) k = p3
      generalize qPoch (q ^ 4) (q ^ 4) (k + 1) = d1
      generalize qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) (k + 1) = d2
      generalize qPoch (A * q ^ (4 + 2 * (M + 1))) (q ^ 4) (k + 1) = d3
      generalize (1 - A * q ^ 2) = c1 at hc1 ⊢
      generalize (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) = c2 at hc2 ⊢
      generalize (1 - A * q ^ (6 * (k + 1))) = c3 at hc3 ⊢
      generalize (1 - q ^ (-((2 * (M + 1) : ℕ) : ℤ))) = c4 at hc4 ⊢
      generalize (1 - A) = cA
      generalize (1 - A * q ^ (6 * (k + 1) + 2)) = f1
      generalize (1 - A * (q ^ 2) ^ (k + 1)) = f2
      generalize (1 - q ^ (2 + 2 * M)) = f3
      generalize (1 - q ^ (2 * (M + 1) + 2 * (k + 1))) = f4
      generalize (1 - q ^ (-((2 * M : ℕ) : ℤ)) * (q ^ 2) ^ k) = f5
      generalize (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ (k + 1)) = f6
      generalize (-1 : F) ^ (k + 1) = e1
      generalize q ^ (3 * (k + 1) * (k + 1)) = e2
      generalize (A / q) ^ (k + 1) = e3
      generalize q ^ (2 * (k + 1)) = e4
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      calc c1 * c2⁻¹ * (e1 * f1 * c1⁻¹ * (p1 * f2 * cA⁻¹ * (p2 * f3 * f4⁻¹) * (p3 * f5)) *
            (d1⁻¹ * (d2⁻¹ * f6⁻¹ * c2) * d3⁻¹) * e2 * (e3 * e4))
          = (c1 * c1⁻¹) * (c2 * c2⁻¹) *
            (e1 * cA⁻¹ * (p1 * p2 * p3) * (d1⁻¹ * d2⁻¹ * d3⁻¹) * e2 * e3 *
              (f1 * f2 * f6⁻¹ * (f3 * f4⁻¹) * f5 * e4)) := by ring
        _ = (c3 * c3⁻¹) * (c4 * c4⁻¹) *
            (e1 * cA⁻¹ * (p1 * p2 * p3) * (d1⁻¹ * d2⁻¹ * d3⁻¹) * e2 * e3 *
              (f1 * f2 * f6⁻¹ * (f3 * f4⁻¹) * f5 * e4)) := by rw [hc1, hc2, hc3, hc4]
        _ = _ := by ring
    rw [hM_rel]
    have h_z1 : q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) = q ^ 2 / q ^ (2 * (M + 1)) := by
      rw [zpow_sub₀ hq, zpow_natCast]; norm_cast
    have h_z2 : q ^ (-((2 * (M + 1) : ℕ) : ℤ)) = (q ^ (2 * (M + 1)))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have h_z3 : q ^ (-((2 * M : ℕ) : ℤ)) = (q ^ (2 * M))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hpowM0 : q ^ (2 * M) ≠ 0 := pow_ne_zero _ hq
    rw [h_z1] at hD1_last_ne ⊢
    rw [h_z2] at hN0_ne ⊢
    rw [h_z3]
    have hqM : q ^ (2 * (M + 1)) = q ^ (2 * M) * q ^ 2 := by ring
    have hq2k : (q ^ 2) ^ (k + 1) = (q ^ 2) ^ k * q ^ 2 := pow_succ _ k
    have hq4k : (q ^ 4) ^ (k + 1) = (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 4 := by ring
    have hq6k : q ^ (6 * (k + 1)) = (q ^ 2) ^ k * (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 6 := by ring
    have hq6k1 : q ^ (6 * (k + 1 + 1)) = (q ^ 2) ^ k * (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 12 := by ring
    have hq6k2 : q ^ (6 * (k + 1) + 2) = (q ^ 2) ^ k * (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 8 := by ring
    have hq2Mk : q ^ (2 * (M + 1) + 2 * (k + 1)) = q ^ (2 * M) * (q ^ 2) ^ k * q ^ 4 := by ring
    have hq2Mk1 : q ^ (2 * (M + 1) + 2 * (k + 1 + 1)) = q ^ (2 * M) * (q ^ 2) ^ k * q ^ 6 := by ring
    have hq2M4k : q ^ (2 * (M + 1) + 4 * (k + 1)) = q ^ (2 * M) * (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 6 := by ring
    have hq2M4k1 : q ^ (2 * (M + 1) + 4 * (k + 1 + 1)) = q ^ (2 * M) * (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 10 := by ring
    have hq4k1 : q ^ (4 * (k + 1)) = (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 4 := by ring
    have hq4k2 : q ^ (4 * (k + 1 + 1)) = (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 8 := by ring
    have hq2M2 : q ^ (2 + 2 * M) = q ^ (2 * M) * q ^ 2 := by ring
    have hq2M4 : q ^ (2 + 2 * (M + 1)) = q ^ (2 * M) * q ^ 4 := by ring
    have hq4M4 : q ^ (4 + 2 * (M + 1)) = q ^ (2 * M) * q ^ 6 := by ring
    have hq6s3 : q ^ (6 * (k + 1) + 3) = (q ^ 2) ^ k * (q ^ 2) ^ k * (q ^ 2) ^ k * q ^ 9 := by ring
    have hq2s : q ^ (2 * (k + 1)) = (q ^ 2) ^ k * q ^ 2 := by ring
    rw [hqM] at hD1_last_ne hN0_ne ⊢
    rw [hq4k] at hD1_last_ne hD2_last_ne ⊢
    rw [hq4M4] at hD2_last_ne ⊢
    rw [hq6k] at h6s ⊢
    rw [hq6k1] at h6s1 ⊢
    rw [hq2Mk] at hM2s ⊢
    rw [hq2Mk1] at hM2s1 ⊢
    rw [hq4k2] at hq4_s1 ⊢
    rw [hq2k, hq6k2, hq2M4k, hq2M4k1, hq4k1, hq2M2, hq2M4, hq6s3, hq2s]
    have halg := termS_wz_succ_alg hq hpowM0 h6s h6s1 hM2s hM2s1 hq4_s1 hD1_last_ne hD2_last_ne hN0_ne
    linear_combination termS A q (M + 1) (k + 1) * halg

/-- **Lemma 3.1 (Terminating quadratic summation):**
For every `M : ℕ` and generic `A, q` in a field `F`,
`quadSum A q M = rhsS A q M`. -/
theorem quad_sum_eval {q : F} (hq : q ≠ 0) :
    ∀ (M : ℕ) (A : F),
      (∀ j, 1 ≤ j → j ≤ 2 * M + 2 → 1 - q ^ (2 * j) ≠ 0) →
      (∀ j : ℤ, Even j → -((2 * M : ℕ) : ℤ) ≤ j → j ≤ ((6 * M + 6 : ℕ) : ℤ) → 1 - A * q ^ j ≠ 0) →
      quadSum A q M = rhsS A q M := by
  intro M
  induction M with
  | zero =>
    intro A _ hA
    have hA0 : 1 - A ≠ 0 := by simpa using hA 0 ⟨0, rfl⟩ (by omega) (by omega)
    simp [quadSum, termS, rhsS, div_self hA0]
  | succ M ih =>
    intro A hq_ne hA_ne
    have hA_den0 : 1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) ≠ 0 :=
      hA_ne (2 - ((2 * (M + 1) : ℕ) : ℤ)) ⟨1 - (M + 1 : ℤ), by push_cast; ring⟩ (by omega) (by omega)
    have hden1 : qPoch (A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) (q ^ 4) ((M + 1 + 1) / 2) ≠ 0 := by
      unfold qPoch
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      rw [mem_range] at hj
      have : A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ j =
          A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ) + ((4 * j : ℕ) : ℤ)) := by
        rw [mul_assoc, ← pow_mul, ← zpow_natCast q (4 * j), ← zpow_add₀ hq]
      rw [this]
      exact hA_ne _ ⟨1 - (M + 1 : ℤ) + 2 * j, by push_cast; ring⟩ (by omega) (by omega)
    have hden2 : qPoch (A * q ^ 2 * q ^ (2 - ((2 * M : ℕ) : ℤ))) (q ^ 4) ((M + 1) / 2) ≠ 0 := by
      unfold qPoch
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      rw [mem_range] at hj
      have : A * q ^ 2 * q ^ (2 - ((2 * M : ℕ) : ℤ)) * (q ^ 4) ^ j =
          A * q ^ (4 - ((2 * M : ℕ) : ℤ) + ((4 * j : ℕ) : ℤ)) := by
        rw [mul_assoc, mul_assoc, ← pow_mul, ← zpow_natCast q (4 * j), ← zpow_natCast q 2,
          ← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 2; push_cast; ring
      rw [this]
      exact hA_ne _ ⟨2 - (M : ℤ) + 2 * j, by push_cast; ring⟩ (by omega) (by omega)
    rw [rhsS_recurrence hq M hA_den0 hden1 hden2]
    have ih' : quadSum (A * q ^ 2) q M = rhsS (A * q ^ 2) q M := by
      refine ih (A * q ^ 2) (fun j hj1 hj2 => hq_ne j hj1 (by omega)) fun j hje hj1 hj2 => ?_
      have hpow : A * q ^ 2 * q ^ j = A * q ^ (j + 2) := by
        rw [mul_assoc, ← zpow_natCast q 2, ← zpow_add₀ hq]; congr 2; ring
      rw [hpow]
      rcases hje with ⟨k, rfl⟩
      exact hA_ne (k + k + 2) ⟨k + 1, by ring⟩ (by omega) (by omega)
    rw [← ih']
    unfold quadSum
    rw [mul_sum]
    have hext : ∑ s ∈ range (M + 1),
        (1 - A * q ^ 2) / (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) * termS (A * q ^ 2) q M s =
        ∑ s ∈ range (M + 2),
        (1 - A * q ^ 2) / (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) * termS (A * q ^ 2) q M s := by
      rw [sum_range_succ _ (M + 1), termS_eq_zero_of_gt hq (Nat.lt_succ_self M), mul_zero,
        add_zero]
    rw [hext, ← sub_eq_zero, ← sum_sub_distrib]
    have hstep : ∀ s ∈ range (M + 2),
        termS A q (M + 1) s -
          (1 - A * q ^ 2) / (1 - A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ))) * termS (A * q ^ 2) q M s =
        GS A q (M + 1) (s + 1) - GS A q (M + 1) s := by
      intro s hs
      rw [mem_range] at hs
      refine termS_wz_step hq M s ?_ ?_ hA_den0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa using hA_ne 0 ⟨0, rfl⟩ (by omega) (by omega)
      · rw [← zpow_natCast q 2]; exact hA_ne 2 ⟨1, by ring⟩ (by omega) (by omega)
      · rw [← zpow_natCast q (6 * s)]
        exact hA_ne ((6 * s : ℕ) : ℤ) ⟨3 * s, by push_cast; ring⟩ (by omega) (by omega)
      · rw [← zpow_natCast q (6 * (s + 1))]
        exact hA_ne ((6 * (s + 1) : ℕ) : ℤ) ⟨3 * (s + 1), by push_cast; ring⟩ (by omega) (by omega)
      · exact hq_ne (M + 1) (by omega) (by omega)
      · have : 2 * (M + 1) + 2 * s = 2 * (M + 1 + s) := by ring
        rw [this]; exact hq_ne (M + 1 + s) (by omega) (by omega)
      · have : 2 * (M + 1) + 2 * (s + 1) = 2 * (M + 2 + s) := by ring
        rw [this]; exact hq_ne (M + 2 + s) (by omega) (by omega)
      · unfold qPoch
        refine prod_ne_zero_iff.mpr fun j hj => ?_
        rw [mem_range] at hj
        have : q ^ 4 * (q ^ 4) ^ j = q ^ (2 * (2 * j + 2)) := by ring
        rw [this]
        exact hq_ne (2 * j + 2) (by omega) (by omega)
      · have : 4 * (s + 1) = 2 * (2 * (s + 1)) := by ring
        rw [this]; exact hq_ne (2 * (s + 1)) (by omega) (by omega)
      · unfold qPoch
        refine prod_ne_zero_iff.mpr fun j hj => ?_
        rw [mem_range] at hj
        have : A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ)) * (q ^ 4) ^ j =
            A * q ^ (2 - ((2 * (M + 1) : ℕ) : ℤ) + ((4 * j : ℕ) : ℤ)) := by
          rw [mul_assoc, ← pow_mul, ← zpow_natCast q (4 * j), ← zpow_add₀ hq]
        rw [this]
        have hjM : j ≤ M + 1 := by omega
        exact hA_ne (2 - ((2 * (M + 1) : ℕ) : ℤ) + ((4 * j : ℕ) : ℤ))
          ⟨1 - (M + 1 : ℤ) + 2 * j, by push_cast; ring⟩ (by omega) (by omega)
      · unfold qPoch
        refine prod_ne_zero_iff.mpr fun j hj => ?_
        rw [mem_range] at hj
        have : A * q ^ (4 + 2 * (M + 1)) * (q ^ 4) ^ j =
            A * q ^ ((4 + 2 * (M + 1) + 4 * j : ℕ) : ℤ) := by
          rw [zpow_natCast]; ring
        rw [this]
        have hjM : j ≤ M + 1 := by omega
        exact hA_ne ((4 + 2 * (M + 1) + 4 * j : ℕ) : ℤ)
          ⟨2 + (M + 1 : ℤ) + 2 * j, by push_cast; ring⟩ (by omega) (by omega)
    rw [sum_congr rfl hstep, sum_range_sub (GS A q (M + 1)) (M + 2)]
    rw [GS_eq_zero_of_gt hq (Nat.lt_succ_self (M + 1))]
    simp [GS]

end TerminatingQuadSum

end GuoWang
