import Mathlib

/-!
# OEIS A233332: Congruence for 4-Step Composition Sums

Conjecture from OEIS A233332 (L. Edson Jeffery, 2013):
Let $c_n(e) = [x^e] \frac{1 - x}{1 - 2x + x^n}$ be the $(n-1)$-step Fibonacci sequence,
defined by $c_n(0) = c_n(1) = 1$ and $c_n(e) = 2 c_n(e-1) - [e \ge n]\, c_n(e - n)$ for $e \ge 2$.
For $n \ge 3$ and $1 \le k \le \lfloor n/2 \rfloor$, define
$$A(n, k) = \sum_{t_0, t_1, t_2, t_3 \in \{1, \dots, n-1\}}
  c_n(e_0)\, c_n(e_1)\, c_n(e_2)\, c_n(e_3),$$
where $e_0 = t_3 - t_0 + k$, $e_1 = t_0 - t_1 + (n - k)$,
$e_2 = t_1 - t_2 + k$, $e_3 = t_2 - t_3 + (n - k)$ (and $c_n(e) = 0$ for $e < 0$).

We prove that for all $n \ge 3$ and $1 \le k \le n - 1$ (in particular $1 \le k \le \lfloor n/2 \rfloor$):
$$A(n, k) \equiv n - 2 \pmod{2^{n-3}}.$$

## Proof Idea
Consider the 180-degree rotation involution $\sigma(t_0, t_1, t_2, t_3) = (t_2, t_3, t_0, t_1)$,
which swaps $(e_0, e_1) \leftrightarrow (e_2, e_3)$ and preserves every summand.
1. **Non-fixed points** ($t \ne \sigma(t)$) pair into $\{t, \sigma(t)\}$, contributing $2 \cdot P(t)$.
   Since $e_0 + e_1 + e_2 + e_3 = 2n$, each $e_i < 2n$, and at most one $e_i \ge n$
   (two $e_i \ge n$ forces opposite $e_i = n$ and the other two $0$, hence $t = \sigma(t)$),
   the 2-adic lower bounds $2^{e-1} \mid c_n(e)$ ($e < n$) and $2^{e-n-1} \mid c_n(e)$ ($n \le e < 2n$)
   give $2^{n-4} \mid P(t)$, so $2^{n-3} \mid 2 \cdot P(t)$.
2. **Fixed points** ($t_0 = t_2, t_1 = t_3$) have $e_0 = e_2$, $e_1 = e_3$, $e_0 + e_1 = n$:
   - If $1 \le e_0, e_1 < n$, then $P(t) = 2^{2n-4} \equiv 0 \pmod{2^{n-3}}$.
   - If $e_0 = 0, e_1 = n$ ($n - 1 - k$ solutions) or $e_0 = n, e_1 = 0$ ($k - 1$ solutions),
     then $P(t) = (2^{n-1} - 1)^2 \equiv 1 \pmod{2^{n-3}}$.
   Summing gives $(n - 1 - k) + (k - 1) = n - 2 \pmod{2^{n-3}}$.
-/

namespace OeisA233332

/-- The $(n-1)$-step Fibonacci sequence $c_n(e) = [x^e] \frac{1-x}{1-2x+x^n}$ for $n \ge 2$. -/
def c (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | e + 2 =>
    if hn : 2 ≤ n then
      2 * c n (e + 1) - if n ≤ e + 2 then c n (e + 2 - n) else 0
    else 0
termination_by e => e

/-- Extension of `c n` to `ℤ` by `0` on negative inputs. -/
def cZ (n : ℕ) (e : ℤ) : ℤ :=
  if 0 ≤ e then c n e.toNat else 0

/-- 4-tuple type representing `(t_0, t_1, t_2, t_3) ∈ {1, ..., n-1}^4` shifted by `-1`. -/
abbrev Tuple (n : ℕ) := Fin (n - 1) × Fin (n - 1) × Fin (n - 1) × Fin (n - 1)

/-- The summand $c_n(e_0) c_n(e_1) c_n(e_2) c_n(e_3)$ for a 4-tuple $t$. -/
def term (n k : ℕ) (t : Tuple n) : ℤ :=
  let (t0, t1, t2, t3) := t
  let e0 : ℤ := (t3 : ℤ) - (t0 : ℤ) + k
  let e1 : ℤ := (t0 : ℤ) - (t1 : ℤ) + ((n : ℤ) - k)
  let e2 : ℤ := (t1 : ℤ) - (t2 : ℤ) + k
  let e3 : ℤ := (t2 : ℤ) - (t3 : ℤ) + ((n : ℤ) - k)
  cZ n e0 * cZ n e1 * cZ n e2 * cZ n e3

/-- The OEIS A233332 array $A(n, k)$. -/
def A (n k : ℕ) : ℤ :=
  ∑ t : Tuple n, term n k t

lemma c_zero (n : ℕ) : c n 0 = 1 := by simp [c]
lemma c_one (n : ℕ) : c n 1 = 1 := by simp [c]

lemma c_add_two {n : ℕ} (hn : 2 ≤ n) (e : ℕ) :
    c n (e + 2) = 2 * c n (e + 1) - if n ≤ e + 2 then c n (e + 2 - n) else 0 := by
  rw [c]; simp [hn]

lemma c_eq_pow {n e : ℕ} (hn : 2 ≤ n) (he1 : 1 ≤ e) (he2 : e < n) :
    c n e = (2 : ℤ) ^ (e - 1) := by
  induction e with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [c_one]
    | succ r =>
      rw [c_add_two hn r]
      have hlt : ¬ n ≤ r + 2 := by omega
      simp only [hlt, ↓reduceIte, sub_zero]
      rw [ih (by omega) (by omega)]
      have h1 : r + 1 - 1 = r := by omega
      have h2 : r + 1 + 1 - 1 = r + 1 := by omega
      rw [h1, h2]
      ring

lemma c_self {n : ℕ} (hn : 2 ≤ n) : c n n = (2 : ℤ) ^ (n - 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [c_add_two hn m]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, c_zero]
  rw [c_eq_pow hn (by omega) (by omega)]
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 2 - 1 = m + 1 := by omega
  rw [h1, h2]
  ring

lemma dvd_c_lt {n e : ℕ} (hn : 2 ≤ n) (he : e < n) :
    (2 : ℤ) ^ (e - 1) ∣ c n e := by
  cases e with
  | zero => simp [c_zero]
  | succ m =>
    rw [c_eq_pow hn (by omega) he]

lemma dvd_c_ge {n e : ℕ} (hn : 2 ≤ n) (he1 : n ≤ e) (he2 : e < 2 * n) :
    (2 : ℤ) ^ (e - n - 1) ∣ c n e := by
  by_cases h : e = n
  · subst h; simp
  · obtain ⟨m, rfl⟩ : ∃ m, e = n + 1 + m := ⟨e - n - 1, by omega⟩
    have hm : m ≤ n - 2 := by omega
    have hsub : n + 1 + m - n - 1 = m := by omega
    rw [hsub]
    induction m with
    | zero => simp
    | succ r ih =>
      have heq : n + 1 + (r + 1) = (n + r) + 2 := by omega
      rw [heq, c_add_two hn (n + r)]
      have hle : n ≤ n + r + 2 := by omega
      simp only [hle, ↓reduceIte]
      have hsub1 : n + r + 2 - n = r + 2 := by omega
      have hsub2 : n + r + 1 = n + 1 + r := by omega
      have hcr : c n (r + 2) = (2 : ℤ) ^ (r + 1) := by
        rw [c_eq_pow hn (by omega) (by omega)]
        rfl
      rw [hsub1, hsub2, hcr]
      have h1 : (2 : ℤ) ^ (r + 1) ∣ 2 * c n (n + 1 + r) := by
        rw [pow_succ']
        exact mul_dvd_mul_left 2 (ih (by omega) (by omega) (by omega) (by omega) (by omega))
      exact dvd_sub h1 dvd_rfl

/-- Rotation by 180 degrees on 4-tuples. -/
def rot {n : ℕ} (t : Tuple n) : Tuple n :=
  (t.2.2.1, t.2.2.2, t.1, t.2.1)

lemma rot_invol {n : ℕ} (t : Tuple n) : rot (rot t) = t := by
  rcases t with ⟨t0, t1, t2, t3⟩
  rfl

lemma term_rot {n k : ℕ} (t : Tuple n) : term n k (rot t) = term n k t := by
  rcases t with ⟨t0, t1, t2, t3⟩
  simp only [rot, term]
  ring

/-- For any non-fixed point `t` of `rot`, `2^(n-4) ∣ term n k t`. -/
lemma dvd_term_nonfixed {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (_hk2 : k ≤ n - 1)
    {t : Tuple n} (hne : rot t ≠ t) :
    (2 : ℤ) ^ (n - 4) ∣ term n k t := by
  rcases t with ⟨t0, t1, t2, t3⟩
  simp only [term]
  set e0 : ℤ := (t3 : ℤ) - (t0 : ℤ) + k
  set e1 : ℤ := (t0 : ℤ) - (t1 : ℤ) + ((n : ℤ) - k)
  set e2 : ℤ := (t1 : ℤ) - (t2 : ℤ) + k
  set e3 : ℤ := (t2 : ℤ) - (t3 : ℤ) + ((n : ℤ) - k)
  by_cases hpos : 0 ≤ e0 ∧ 0 ≤ e1 ∧ 0 ≤ e2 ∧ 0 ≤ e3
  · rcases hpos with ⟨h0, h1, h2, h3⟩
    simp only [cZ, h0, h1, h2, h3, ↓reduceIte]
    set a0 := e0.toNat
    set a1 := e1.toNat
    set a2 := e2.toNat
    set a3 := e3.toNat
    have ht0 : (t0 : ℤ) < n - 1 := by omega
    have ht1 : (t1 : ℤ) < n - 1 := by omega
    have ht2 : (t2 : ℤ) < n - 1 := by omega
    have ht3 : (t3 : ℤ) < n - 1 := by omega
    have ha0 : (a0 : ℤ) = e0 := Int.toNat_of_nonneg h0
    have ha1 : (a1 : ℤ) = e1 := Int.toNat_of_nonneg h1
    have ha2 : (a2 : ℤ) = e2 := Int.toNat_of_nonneg h2
    have ha3 : (a3 : ℤ) = e3 := Int.toNat_of_nonneg h3
    have hsum : a0 + a1 + a2 + a3 = 2 * n := by omega
    have hlt0 : a0 < 2 * n := by omega
    have hlt1 : a1 < 2 * n := by omega
    have hlt2 : a2 < 2 * n := by omega
    have hlt3 : a3 < 2 * n := by omega
    -- At most one of a0, a1, a2, a3 is ≥ n (otherwise rot t = t).
    have hne_val : (t0 : ℤ) ≠ (t2 : ℤ) ∨ (t1 : ℤ) ≠ (t3 : ℤ) := by
      by_contra h
      push Not at h
      apply hne
      simp only [rot, Prod.mk.injEq]
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    have hatmost1 : (if n ≤ a0 then 1 else 0) + (if n ≤ a1 then 1 else 0) +
        (if n ≤ a2 then 1 else 0) + (if n ≤ a3 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    -- Combine 2-adic divisibilities of the 4 factors.
    let v (a : ℕ) : ℕ := if a < n then a - 1 else a - n - 1
    have hdv (a : ℕ) (ha : a < 2 * n) : (2 : ℤ) ^ (v a) ∣ c n a := by
      dsimp only [v]
      split_ifs with hlt
      · exact dvd_c_lt (by omega) hlt
      · exact dvd_c_ge (by omega) (by omega) ha
    have hv_sum : n - 4 ≤ v a0 + v a1 + v a2 + v a3 := by
      dsimp only [v]
      split_ifs at hatmost1 ⊢ <;> omega
    have hprod : (2 : ℤ) ^ (v a0 + v a1 + v a2 + v a3) ∣
        c n a0 * c n a1 * c n a2 * c n a3 := by
      rw [pow_add, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (hdv a0 hlt0) (hdv a1 hlt1)) (hdv a2 hlt2))
        (hdv a3 hlt3)
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hv_sum) hprod
  · have hzero : cZ n e0 * cZ n e1 * cZ n e2 * cZ n e3 = 0 := by
      simp only [not_and_or, not_le] at hpos
      rcases hpos with h | h | h | h <;>
        simp [cZ, not_le.mpr h]
    rw [hzero]
    exact dvd_zero _

/-- Sum of `term n k` over all non-fixed points of `rot` is divisible by `2^(n-3)`. -/
lemma dvd_sum_nonfixed {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (2 : ℤ) ^ (n - 3) ∣
      ∑ t ∈ Finset.univ.filter (fun t : Tuple n => rot t ≠ t), term n k t := by
  set S := Finset.univ.filter (fun t : Tuple n => rot t ≠ t)
  let lt (t : Tuple n) : Prop :=
    t.1.val < t.2.2.1.val ∨ (t.1.val = t.2.2.1.val ∧ t.2.1.val < t.2.2.2.val)
  have hdec : DecidablePred lt := inferInstance
  set S1 := S.filter lt
  set S2 := S.filter (fun t => ¬ lt t)
  have hsplit : ∑ t ∈ S, term n k t = (∑ t ∈ S1, term n k t) + ∑ t ∈ S2, term n k t := by
    rw [← Finset.sum_filter_add_sum_filter_not S lt]
  have hbij : ∑ t ∈ S1, term n k t = ∑ t ∈ S2, term n k t := by
    refine Finset.sum_bij (fun t _ => rot t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨?_, ?_⟩
      · intro h
        exact ht.1 (by rw [rot_invol] at h; exact h.symm)
      · dsimp only [lt, rot] at ht ⊢; omega
    · intro a _ b _ h
      have := congrArg rot h
      simpa [rot_invol] using this
    · intro b hb
      refine ⟨rot b, ?_, rot_invol b⟩
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨?_, ?_⟩
      · intro h
        exact hb.1 (by rw [rot_invol] at h; exact h.symm)
      · have hne : b.1.val ≠ b.2.2.1.val ∨ b.2.1.val ≠ b.2.2.2.val := by
          by_contra h; push Not at h; apply hb.1
          rcases b with ⟨b0, b1, b2, b3⟩
          simp only [rot, Prod.mk.injEq]
          exact ⟨Fin.ext h.1.symm, Fin.ext h.2.symm, Fin.ext h.1, Fin.ext h.2⟩
        dsimp only [lt, rot] at hb ⊢; omega
    · intro t _
      exact (term_rot t).symm
  rw [hsplit, ← hbij, ← two_mul]
  have hpow : n - 3 = (n - 4) + 1 := by omega
  rw [hpow, pow_succ']
  apply mul_dvd_mul_left 2
  apply Finset.dvd_sum
  intro t ht
  simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact dvd_term_nonfixed hn hk1 hk2 ht.1

/-- Contribution of fixed points of `rot` is `≡ n - 2 [ZMOD 2^(n-3)]`. -/
lemma sum_fixed_mod {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (∑ t ∈ Finset.univ.filter (fun t : Tuple n => rot t = t), term n k t) ≡
      (n - 2 : ℤ) [ZMOD (2 : ℤ) ^ (n - 3)] := by
  -- Reindex fixed points by `Fin (n - 1) × Fin (n - 1)`.
  have hreindex :
      ∑ t ∈ Finset.univ.filter (fun t : Tuple n => rot t = t), term n k t =
        ∑ p : Fin (n - 1) × Fin (n - 1), term n k (p.1, p.2, p.1, p.2) := by
    symm
    refine Finset.sum_bij (fun p _ => (p.1, p.2, p.1, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases t with ⟨t0, t1, t2, t3⟩
      simp only [rot, Prod.mk.injEq] at ht
      refine ⟨(t0, t1), Finset.mem_univ _, ?_⟩
      simp [ht.1, ht.2.1]
    · intro _ _; rfl
  rw [hreindex]
  -- Define indicator for the boundary fixed points (`e0 = 0` or `e1 = 0`).
  let isBdy (p : Fin (n - 1) × Fin (n - 1)) : Prop :=
    p.1.val = p.2.val + k ∨ p.2.val = p.1.val + (n - k)
  have hterm_mod : ∀ p : Fin (n - 1) × Fin (n - 1),
      term n k (p.1, p.2, p.1, p.2) ≡ (if isBdy p then (1 : ℤ) else 0) [ZMOD (2 : ℤ) ^ (n - 3)] := by
    intro ⟨a, b⟩
    simp only [term, isBdy]
    set e0 : ℤ := (b : ℤ) - (a : ℤ) + k
    set e1 : ℤ := (a : ℤ) - (b : ℤ) + ((n : ℤ) - k)
    have hcn_sq : (c n n) ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ (n - 3)] := by
      rw [c_self (by omega), Int.modEq_iff_dvd]
      have h1 : (1 : ℤ) - ((2 : ℤ) ^ (n - 1) - 1) ^ 2 =
          (2 : ℤ) ^ (n - 1) * (2 - (2 : ℤ) ^ (n - 1)) := by ring
      rw [h1]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) _
    split_ifs with hb
    · rcases hb with h | h
      · have he0 : e0 = 0 := by omega
        have he1 : e1 = n := by omega
        simp only [he0, he1, cZ, le_refl, ↓reduceIte, Int.toNat_zero, c_zero,
          Int.toNat_natCast, mul_one, Nat.cast_nonneg]
        simpa [sq] using hcn_sq
      · have he0 : e0 = n := by omega
        have he1 : e1 = 0 := by omega
        simp only [he0, he1, cZ, le_refl, ↓reduceIte, Int.toNat_zero, c_zero,
          Int.toNat_natCast, mul_one, Nat.cast_nonneg]
        simpa [sq] using hcn_sq
    · by_cases hpos : 0 ≤ e0 ∧ 0 ≤ e1
      · rcases hpos with ⟨h0, h1⟩
        have hgt0 : 1 ≤ e0.toNat := by omega
        have hgt1 : 1 ≤ e1.toNat := by omega
        have hlt0 : e0.toNat < n := by omega
        have hlt1 : e1.toNat < n := by omega
        simp only [cZ, h0, h1, ↓reduceIte]
        rw [c_eq_pow (by omega) hgt0 hlt0, c_eq_pow (by omega) hgt1 hlt1]
        rw [Int.modEq_zero_iff_dvd]
        have hpow : (2 : ℤ) ^ (e0.toNat - 1) * (2 : ℤ) ^ (e1.toNat - 1) *
            (2 : ℤ) ^ (e0.toNat - 1) * (2 : ℤ) ^ (e1.toNat - 1) =
            (2 : ℤ) ^ (2 * n - 4) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        rw [hpow]
        exact pow_dvd_pow (2 : ℤ) (by omega)
      · have hzero : cZ n e0 * cZ n e1 * cZ n e0 * cZ n e1 = 0 := by
          simp only [not_and_or, not_le] at hpos
          rcases hpos with h | h <;> simp [cZ, not_le.mpr h]
        rw [hzero]
  -- Sum the congruences over all pairs `p`.
  have hsum_mod : (∑ p : Fin (n - 1) × Fin (n - 1), term n k (p.1, p.2, p.1, p.2)) ≡
      (∑ p : Fin (n - 1) × Fin (n - 1), if isBdy p then (1 : ℤ) else 0)
      [ZMOD (2 : ℤ) ^ (n - 3)] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro p _
    exact Int.modEq_iff_dvd.mp (hterm_mod p)
  -- Count the boundary pairs: `(n - 1 - k) + (k - 1) = n - 2`.
  have hcount : (∑ p : Fin (n - 1) × Fin (n - 1), if isBdy p then (1 : ℤ) else 0) = (n - 2 : ℤ) := by
    rw [Finset.sum_boole]
    set B1 := Finset.univ.filter (fun p : Fin (n - 1) × Fin (n - 1) => p.1.val = p.2.val + k)
    set B2 := Finset.univ.filter (fun p : Fin (n - 1) × Fin (n - 1) => p.2.val = p.1.val + (n - k))
    have hunion : Finset.univ.filter isBdy = B1 ∪ B2 := by
      ext p; simp [B1, B2, isBdy]
    have hdisj : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [B1, B2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hc1 : B1.card = n - 1 - k := by
      rw [← Fintype.card_fin (n - 1 - k)]
      refine Finset.card_bij (fun p _ => ⟨p.2.val, by
          simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at *; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb h
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
      · intro b _
        refine ⟨(⟨b.val + k, by omega⟩, ⟨b.val, by omega⟩), ?_, by simp⟩
        simp [B1]
    have hc2 : B2.card = k - 1 := by
      rw [← Fintype.card_fin (k - 1)]
      refine Finset.card_bij (fun p _ => ⟨p.1.val, by
          simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at *; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb h
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
      · intro a _
        refine ⟨(⟨a.val, by omega⟩, ⟨a.val + (n - k), by omega⟩), ?_, by simp⟩
        simp [B2]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  rwa [hcount] at hsum_mod

/-- **Main Theorem (OEIS A233332 Conjecture, generalized to `1 ≤ k ≤ n - 1`):**
For all `n ≥ 3` and `1 ≤ k ≤ n - 1`, `A(n, k) ≡ n - 2 [ZMOD 2^(n-3)]`. -/
theorem oeis_a233332_gen {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    A n k ≡ (n - 2 : ℤ) [ZMOD (2 : ℤ) ^ (n - 3)] := by
  by_cases hn4 : n = 3
  · subst hn4
    simp [Int.modEq_one]
  · have hn' : 4 ≤ n := by omega
    unfold A
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Tuple n => rot t = t)]
    have hnf := Int.modEq_zero_iff_dvd.mpr (dvd_sum_nonfixed hn' hk1 hk2)
    have hf := sum_fixed_mod hn' hk1 hk2
    simpa using hf.add hnf

/-- **OEIS A233332 Conjecture (as stated on OEIS):**
For all `n ≥ 3` and `1 ≤ k ≤ ⌊n/2⌋`, `A(n, k) ≡ n - 2 [ZMOD 2^(n-3)]`. -/
theorem oeis_a233332 {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    A n k ≡ (n - 2 : ℤ) [ZMOD (2 : ℤ) ^ (n - 3)] :=
  oeis_a233332_gen hn hk1 (by omega)

end OeisA233332
