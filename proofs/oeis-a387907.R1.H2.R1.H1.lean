import OMAReductions.R_oeis_a387907_R1_H2_R1
import Mathlib
/-! The last six digits of `2^n` are periodic in `n ≥ 6` with period `12500`; for each class the
explicit tail `2^r mod 10^6` has an odd digit, which is a digit of `2^n`. -/
lemma OMA.A387907.step (m : ℕ) (hm : 6 ≤ m) : 2 ^ (m + 12500) % 1000000 = 2 ^ m % 1000000 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
  have h : 2 ^ 12506 % 1000000 = 64 := by decide +kernel
  rw [show t + 6 + 12500 = t + 12506 by omega, pow_add, Nat.mul_mod, h, pow_add, Nat.mul_mod]
  norm_num

lemma OMA.A387907.period (q r : ℕ) (hr : 6 ≤ r) : 2 ^ (12500 * q + r) % 1000000 = 2 ^ r % 1000000 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 12500 * (q + 1) + r = (12500 * q + r) + 12500 by ring, OMA.A387907.step _ (by omega), ih]

lemma OMA.A387907.digit (i : ℕ) : ∀ x : ℕ, Odd (x / 10 ^ i % 10) → ∃ d ∈ Nat.digits 10 x, Odd d := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    exact ⟨x % 10, by rw [Nat.digits_def' (by norm_num) hx0]; exact List.mem_cons_self .., hx⟩
  | succ i ih =>
    intro x hx
    have hx' : Odd (x / 10 / 10 ^ i % 10) := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    obtain ⟨d, hd, hod⟩ := ih (x / 10) hx'
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hd
      · exact h
    exact ⟨d, by rw [Nat.digits_def' (by norm_num) hx0]; exact List.mem_cons_of_mem _ hd, hod⟩


private lemma digit5_congr {x y : ℕ} (h : x % 1000000 = y % 1000000) :
    x / 10 ^ 5 % 10 = y / 10 ^ 5 % 10 := by
  omega

private lemma c (n r : ℕ) (h : n % 12500 = r) (hr : 6 ≤ r) (hd : Odd (2 ^ r / 10 ^ 5 % 10)) :
    ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 2 ^ r % 1000000 := by
    rw [show n = 12500 * (n / 12500) + r by omega, OMA.A387907.period _ _ (by omega)]
  apply OMA.A387907.digit 5
  rw [show 2 ^ n / 10 ^ 5 % 10 = 2 ^ r / 10 ^ 5 % 10 from digit5_congr ht]
  exact hd

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a387907_R1_H2_R1.H1 := by
  intro n _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals exact c n _ h (by norm_num) (by decide +kernel)
