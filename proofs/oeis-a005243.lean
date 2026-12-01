import OMAStatements.S_oeis_a005243

open Finset Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a005243.main := by
  intro S rule
  refine Set.infinite_of_forall_exists_gt fun K => ?_
  by_contra! h
  have hm z (hz : K < z) : z ∈ S := by_contra fun hn => Nat.not_le_of_gt hz (h z ⟨by omega, hn⟩)
  set e := K ^ 2 + K + 2
  set v := 2 ^ e
  have hv : K ^ 2 + K + 2 < v := Nat.lt_two_pow_self
  rcases (rule (2 * v ^ 2)).mp (hm _ (by nlinarith)) with _ | _ | ⟨x, _, y, _, hxy, _, hs⟩ <;> try nlinarith
  have ht n : (∑ i ∈ range (n + 1), i) * 2 = (n + 1) * n := sum_range_id_mul_two _
  have hy := ht y
  by_cases hx : K < x
  · rw [filter_eq_self.mpr fun z hz => hm z (hx.trans_le (mem_Icc.mp hz).1)] at hs
    have hsp := sum_range_add_sum_Ico (·) (show x ≤ y + 1 by omega)
    rw [show Ico x (y + 1) = Icc x y by ext; simp] at hsp
    have hx2 := sum_range_id_mul_two x
    have hf : (y - x + 1) * (x + y) = 2 ^ (2 * e + 2) := by
      have : 2 * (2 * v ^ 2) = 2 ^ (2 * e + 2) := by dsimp [v]; ring
      zify [show 1 ≤ x by omega, show x ≤ y by omega] at hx2 hy hsp hs this ⊢; nlinarith
    have hp {d} (hd : d ∣ 2 ^ (2 * e + 2)) : d = 1 ∨ 2 ∣ d := by
      obtain ⟨_ | k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd <;> simp [pow_succ]
    have := hp (hf ▸ dvd_mul_right _ _)
    have := hp (hf ▸ dvd_mul_left _ _)
    omega
  · set A := (Icc x y).filter (· ∈ S)
    have hA : A ⊆ range (y + 1) := fun z hz => by simp [A] at hz ⊢; omega
    have hD : range (y + 1) \ A ⊆ range (K + 1) := fun z hz => by
      simp [A] at hz ⊢; by_contra! hk; exact hz.2 (by omega) (by omega) (hm z hk)
    have := sum_le_sum_of_subset (f := (·)) hA
    have := sum_le_sum_of_subset (f := (·)) hD
    have := sum_sdiff (f := (·)) hA
    have := ht K
    by_cases y + 1 ≤ 2 * v <;> nlinarith
