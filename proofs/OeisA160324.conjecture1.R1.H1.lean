import OMAReductions.R_OeisA160324_conjecture1_R1

-- Step OeisA160324.conjecture1.R1.H1: hypothesis H1 of reduction OeisA160324.conjecture1.R1
-- Credit: @Williamnowak

/-!
Every `n ≤ 10 ^ 6` is a square plus a pentagonal number plus a hexagonal number.

A set of naturals is stored as the natural number whose binary digits mark its members. Then
the set of sums `s + f i`, `i < k`, is the bitwise OR of the shifts `S <<< f i`. Three such
steps build the set of all `x ^ 2 + p₅(y) + p₆(z)` with `x ≤ 1000`, `y ≤ 817`, `z ≤ 708`, and one
masked comparison checks that it contains every number up to `10 ^ 6`. The kernel evaluates this
with a few thousand operations on numbers of about three million binary digits.
-/

namespace OMA.A160324

open OeisA160324

/-- The set `{f i | i < k}`. -/
def bits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bits f k ||| 2 ^ f k

/-- The set `{s + f i | s ∈ A, i < k}`. -/
def orShift (A : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orShift A f k ||| (A <<< f k)

lemma testBit_bits (f : ℕ → ℕ) (k n : ℕ) :
    (bits f k).testBit n = true ↔ ∃ i < k, f i = n := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨k, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, e⟩
      · exact Or.inr e

lemma testBit_orShift (A : ℕ) (f : ℕ → ℕ) (k n : ℕ) :
    (orShift A f k).testBit n = true ↔ ∃ i < k, f i ≤ n ∧ A.testBit (n - f i) = true := by
  induction k with
  | zero => simp [orShift]
  | succ k ih =>
    rw [orShift, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨k, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, e⟩
      · exact Or.inr e

lemma sq_le_poly (c y : ℕ) (hc : 3 ≤ c) : y ^ 2 ≤ c * (y * (y - 1) / 2) + y := by
  rcases y with _ | k
  · simp
  · have h1 : (k + 1) * (k + 1 - 1) = k * k + k := by
      rw [Nat.add_sub_cancel]
      ring
    have h2 : 2 ∣ k * k + k := by
      have h := Nat.even_mul_succ_self k
      rw [Nat.mul_succ] at h
      exact even_iff_two_dvd.1 h
    obtain ⟨t, ht⟩ := h2
    rw [h1, ht, Nat.mul_div_cancel_left t (by norm_num)]
    have h3 : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
    have h4 := Nat.mul_le_mul_right t hc
    omega

/-- All sums `x ^ 2 + p₅(y) + p₆(z)` with `x < 1001`, `y < 818`, `z < 709`. -/
def C : ℕ := orShift (orShift (bits OeisA160324.pentagonal 818) hexagonal 709) (fun x => x ^ 2) 1001

lemma cover : C &&& (2 ^ 1000001 - 1) = 2 ^ 1000001 - 1 := by
  decide +kernel

theorem main (n : ℕ) (hn : n ≤ 1000000) : 0 < a n := by
  have h1 : C.testBit n = true := by
    have h := congrArg (fun t => Nat.testBit t n) cover
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h
    have h2 : decide (n < 1000001) = true := decide_eq_true (by omega)
    rw [h2, Bool.and_true] at h
    exact h
  obtain ⟨x, hx, hxn, h3⟩ := (testBit_orShift _ _ _ _).1 h1
  obtain ⟨z, hz, hzn, h4⟩ := (testBit_orShift _ _ _ _).1 h3
  obtain ⟨y, hy, h5⟩ := (testBit_bits _ _ _).1 h4
  have heq : x ^ 2 + OeisA160324.pentagonal y + hexagonal z = n := by omega
  have hy2 : y ^ 2 ≤ OeisA160324.pentagonal y := sq_le_poly (5 - 2) y (by norm_num)
  have hz2 : z ^ 2 ≤ hexagonal z := sq_le_poly (6 - 2) z (by norm_num)
  have hxs : x < n.sqrt + 2 := by
    have : x ≤ n.sqrt := Nat.le_sqrt'.2 hxn
    omega
  have hys : y < n.sqrt + 2 := by
    have : y ≤ n.sqrt := Nat.le_sqrt'.2 (by omega)
    omega
  have hzs : z < n.sqrt + 2 := by
    have : z ≤ n.sqrt := Nat.le_sqrt'.2 (by omega)
    omega
  apply Nat.pos_of_ne_zero
  intro h0
  unfold a at h0
  simp only [Finset.sum_eq_zero_iff, Finset.mem_range] at h0
  have h6 := h0 x hxs y hys z hzs
  rw [if_pos heq] at h6
  exact one_ne_zero h6

end OMA.A160324

theorem OMA.solution : OMA.R_OeisA160324_conjecture1_R1.H1 :=
  fun n hn => OMA.A160324.main n hn
