import Mathlib

/-!
# OEIS A065129: Odd continued fraction periods of `√m` dividing `m`

Source: https://oeis.org/A065129
Conjecture: `A003285(m)` is even or in `A004613` whenever `A003285(m) ∣ m`.
(And moreover, if `m` is odd and `0 < A003285(m)` divides `m`, then `m ∈ A004613`.)

Here `A003285(m)` is the period of the simple continued fraction of `√m` (0 if `m` is a square),
and `A004613` is the set of positive integers whose prime factors are all `≡ 1 (mod 4)`.
-/

namespace OEIS_A065129

/-- State of the division-free Lagrange continued-fraction recurrence for `√m`,
tracking `(P_k, Q_k, P_{k+1}, Q_{k+1})` and the convergents `(p_{k-1}, q_{k-1}, p_k, q_k)`. -/
structure CFState where
  P : ℤ
  Q : ℤ
  P' : ℤ
  Q' : ℤ
  p : ℤ
  q : ℤ
  p' : ℤ
  q' : ℤ

def cfInit (m : ℕ) : CFState :=
  let a0 : ℤ := Nat.sqrt m
  ⟨0, 1, a0, (m : ℤ) - a0 ^ 2, 1, 0, a0, 1⟩

def cfNext (m : ℕ) (s : CFState) : CFState :=
  let a : ℤ := ((Nat.sqrt m : ℤ) + s.P') / s.Q'
  let P'' := a * s.Q' - s.P'
  let Q'' := s.Q + a * (s.P' - P'')
  let p'' := a * s.p' + s.p
  let q'' := a * s.q' + s.q
  ⟨s.P', s.Q', P'', Q'', s.p', s.q', p'', q''⟩

def cfState (m k : ℕ) : CFState := (cfNext m)^[k] (cfInit m)

/-- OEIS A003285: period of the simple continued fraction of `√m` (0 if `m` is a square). -/
noncomputable def cfPeriod (m : ℕ) : ℕ :=
  if (Nat.sqrt m) ^ 2 = m then 0 else sInf {L : ℕ | 0 < L ∧ (cfState m (L - 1)).Q' = 1}

/-- OEIS A004613: positive integers divisible only by primes `≡ 1 (mod 4)`. -/
def InA004613 (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1

lemma cfState_invariant (m k : ℕ) :
    let s := cfState m k
    s.p ^ 2 - (m : ℤ) * s.q ^ 2 = (-1) ^ k * s.Q ∧
    s.p' ^ 2 - (m : ℤ) * s.q' ^ 2 = (-1) ^ (k + 1) * s.Q' ∧
    s.p' * s.p - (m : ℤ) * s.q' * s.q = (-1) ^ k * s.P' := by
  induction k with
  | zero =>
    simp only [cfState, Function.iterate_zero, id_eq, cfInit]
    refine ⟨by ring, by ring, by ring⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [cfState, Function.iterate_succ_apply'] at h1 h2 h3 ⊢
    dsimp only [cfNext]
    set s := (cfNext m)^[k] (cfInit m)
    set a : ℤ := ((Nat.sqrt m : ℤ) + s.P') / s.Q'
    refine ⟨h2, ?_, ?_⟩
    · have hpow : (-1 : ℤ) ^ (k + 1 + 1) = (-1 : ℤ) ^ k := by ring
      have hpow1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by ring
      rw [hpow]
      linear_combination a ^ 2 * h2 + 2 * a * h3 + h1 + a ^ 2 * s.Q' * hpow1
    · linear_combination a * h2 + h3

lemma odd_prime_dvd_of_neg_pell {m p : ℕ} {x y : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : p ∣ m) (hneg : x ^ 2 - (m : ℤ) * y ^ 2 = -1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((x ^ 2 - (m : ℤ) * y ^ 2 : ℤ) : ZMod p) = (-1 : ZMod p) := by
    simpa using congrArg (Int.cast (R := ZMod p)) hneg
  have hm0 : ((m : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact hpm
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, hm0, zero_mul, sub_zero] at hcast
  have hsq : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p), by rw [← sq, hcast]⟩
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  omega

/-- Main theorem (OEIS A065129 conjecture): if `A003285(m)` divides `m`, then `A003285(m)` is
either even or in `A004613`. -/
theorem oeis_a065129 (m : ℕ) (hdvd : cfPeriod m ∣ m) :
    Even (cfPeriod m) ∨ InA004613 (cfPeriod m) := by
  by_cases heven : Even (cfPeriod m)
  · exact Or.inl heven
  · right
    have hodd : Odd (cfPeriod m) := Nat.not_even_iff_odd.mp heven
    have hpos : 0 < cfPeriod m := by rcases hodd with ⟨t, ht⟩; omega
    have hnsq : (Nat.sqrt m) ^ 2 ≠ m := by
      intro hsq; simp [cfPeriod, hsq] at hpos
    have hdef : cfPeriod m = sInf {L : ℕ | 0 < L ∧ (cfState m (L - 1)).Q' = 1} := by
      simp [cfPeriod, hnsq]
    have hne : {L : ℕ | 0 < L ∧ (cfState m (L - 1)).Q' = 1}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at hdef
      omega
    have hmem := Nat.sInf_mem hne
    rw [← hdef] at hmem
    have hinv := (cfState_invariant m (cfPeriod m - 1)).2.1
    rw [Nat.sub_add_cancel hpos, hmem.2, mul_one, hodd.neg_one_pow] at hinv
    refine ⟨hpos, fun p hp hpL => ?_⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even (cfPeriod m) := even_iff_two_dvd.mpr hpL
      exact heven this
    exact odd_prime_dvd_of_neg_pell hp hp2 (hpL.trans hdvd) hinv

/-- Strong corollary (the editorial remark on OEIS A065129): every odd `m` divisible by a
positive period `A003285(m)` belongs to `A004613`. -/
theorem oeis_a065129_odd_term (m : ℕ) (hm_odd : Odd m) (hpos : 0 < cfPeriod m)
    (hdvd : cfPeriod m ∣ m) : InA004613 m := by
  have hm_pos : 0 < m := by rcases hm_odd with ⟨t, ht⟩; omega
  have hodd : Odd (cfPeriod m) := by
    by_contra h
    have h2 : 2 ∣ cfPeriod m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
    have : Even m := even_iff_two_dvd.mpr (h2.trans hdvd)
    exact (Nat.not_even_iff_odd.mpr hm_odd) this
  have hnsq : (Nat.sqrt m) ^ 2 ≠ m := by
    intro hsq; simp [cfPeriod, hsq] at hpos
  have hdef : cfPeriod m = sInf {L : ℕ | 0 < L ∧ (cfState m (L - 1)).Q' = 1} := by
    simp [cfPeriod, hnsq]
  have hne : {L : ℕ | 0 < L ∧ (cfState m (L - 1)).Q' = 1}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at hdef
    omega
  have hmem := Nat.sInf_mem hne
  rw [← hdef] at hmem
  have hinv := (cfState_invariant m (cfPeriod m - 1)).2.1
  rw [Nat.sub_add_cancel hpos, hmem.2, mul_one, hodd.neg_one_pow] at hinv
  refine ⟨hm_pos, fun p hp hpm => ?_⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hpm)
  exact odd_prime_dvd_of_neg_pell hp hp2 hpm hinv

end OEIS_A065129
