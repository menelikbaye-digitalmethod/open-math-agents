import OMAStatements.S_mo_215368
import Mathlib

namespace MO215368Aux

/-- No square lies strictly between two consecutive squares. -/
theorem no_sq_between (k b : ℤ) (h0 : 0 ≤ k) (h1 : k ^ 2 < b ^ 2) (h2 : b ^ 2 < (k + 1) ^ 2) :
    False := by
  have e1 : |k| < |b| := sq_lt_sq.mp h1
  have e2 : |b| < |k + 1| := sq_lt_sq.mp h2
  rw [abs_of_nonneg h0] at e1
  rw [abs_of_nonneg (show (0:ℤ) ≤ k + 1 by linarith)] at e2
  omega

/-- For `|a| ≥ 1` and `n ≥ 2`, `|a^n| ≥ a^2`. -/
theorem pow_big (a : ℤ) (n : ℕ) (ha : 1 ≤ |a|) (hn : 2 ≤ n) : a ^ 2 ≤ |a ^ n| := by
  rw [abs_pow, ← sq_abs]
  exact pow_le_pow_right₀ ha hn

theorem fwd (n : ℕ) (hn : 2 < n) (a b : ℤ) (h : b ^ 2 = a ^ (2 * n) + a - 3) :
    a = 3 ∧ (b = 3 ^ n ∨ b = -3 ^ n) := by
  have hm : a ^ (2 * n) = (a ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hm] at h
  set m := a ^ n with hmdef
  have hsq : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
  rcases lt_trichotomy a 3 with h3 | h3 | h3
  · by_cases hneg : a ≤ -2
    · have hab : 2 ≤ |a| := by rw [abs_of_neg (by linarith)]; linarith
      have hb := pow_big a n (by linarith) (by omega)
      have ha2 : 2 * |a| ≤ a ^ 2 := by
        rw [← sq_abs]; nlinarith
      have hpos : 0 ≤ |m| - 1 := by nlinarith
      exfalso
      refine no_sq_between (|m| - 1) b hpos ?_ ?_
      · rw [h, hsq]; nlinarith [abs_of_neg (show a < 0 by linarith)]
      · rw [h, hsq]; nlinarith
    · by_cases h2 : a = 2
      · subst h2
        have hb := pow_big 2 n (by norm_num) (by omega)
        have hm0 : 0 ≤ m := by positivity
        rw [abs_of_nonneg hm0] at hb
        exfalso
        refine no_sq_between (m - 1) b (by norm_num at hb; linarith) ?_ ?_
        · rw [h]; norm_num at hb; nlinarith
        · rw [h]; nlinarith
      · have hr : a = -1 ∨ a = 0 ∨ a = 1 := by omega
        exfalso
        rcases hr with rfl | rfl | rfl
        · have : m ^ 2 = 1 := by
            rw [hmdef, ← pow_mul]; exact Even.neg_one_pow ⟨n, by ring⟩
          nlinarith [sq_nonneg b]
        · have : m = 0 := by rw [hmdef]; exact zero_pow (by omega)
          rw [this] at h; nlinarith [sq_nonneg b]
        · have : m = 1 := by rw [hmdef]; exact one_pow n
          rw [this] at h; nlinarith [sq_nonneg b]
  · subst h3
    refine ⟨rfl, ?_⟩
    have : b ^ 2 = (3 ^ n) ^ 2 := by rw [h, hmdef]; ring
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  · have hb := pow_big a n (by rw [abs_of_pos (by linarith)]; linarith) (by omega)
    have hm0 : 0 ≤ m := by rw [hmdef]; positivity
    rw [abs_of_nonneg hm0] at hb
    exfalso
    refine no_sq_between m b hm0 ?_ ?_
    · rw [h]; linarith
    · rw [h]; nlinarith

end MO215368Aux

open MO215368Aux in
theorem OMA.solution : type_of% @OMA.S_mo_215368.main := by
  intro n hn a b
  constructor
  · exact fwd n hn a b
  · rintro ⟨rfl, hb | hb⟩ <;> subst hb <;> ring
