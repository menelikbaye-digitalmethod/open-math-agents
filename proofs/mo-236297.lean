import OMAStatements.S_mo_236297
import Mathlib

-- Problem mo-236297: ξ = √2 is a counterexample (as pointed out in a comment on the
-- MathOverflow question). For n ≥ 1 let m = ⌊n√2⌋. Then 2n² - m² is a positive integer, so
-- 1 ≤ (n√2 - m)(n√2 + m) ≤ {n√2} · 3n, whence n {n√2} ≥ 1/3; and n = 0 gives 0. So no term
-- lies within 1/20 of 1/10.

theorem OMA.solution : type_of% @OMA.S_mo_236297.main := by
  intro h
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs1 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have key : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / 3 ≤ (n : ℝ) * Int.fract ((n : ℝ) * Real.sqrt 2) := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set m := ⌊(n : ℝ) * Real.sqrt 2⌋ with hm
    have hfr : Int.fract ((n : ℝ) * Real.sqrt 2) = (n : ℝ) * Real.sqrt 2 - m := rfl
    have hm_le : (m : ℝ) ≤ (n : ℝ) * Real.sqrt 2 := Int.floor_le _
    have hm0 : (0 : ℤ) ≤ m := Int.floor_nonneg.2 (by positivity)
    have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
    have hi := irrational_sqrt_two.natCast_mul (by omega : n ≠ 0)
    have hlt : (m : ℝ) < (n : ℝ) * Real.sqrt 2 :=
      lt_of_le_of_ne hm_le (hi.ne_int m).symm
    have hsq : (m : ℝ) ^ 2 < 2 * (n : ℝ) ^ 2 := by nlinarith
    have hint : m ^ 2 + 1 ≤ 2 * (n : ℤ) ^ 2 := by
      have : m ^ 2 < 2 * (n : ℤ) ^ 2 := by exact_mod_cast hsq
      omega
    have hintR : (m : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hint
    rw [hfr]
    -- (n√2 - m)(n√2 + m) = 2n² - m² ≥ 1 and n√2 + m ≤ 3n
    have hprod : ((n : ℝ) * Real.sqrt 2 - m) * ((n : ℝ) * Real.sqrt 2 + m) ≥ 1 := by
      have : ((n : ℝ) * Real.sqrt 2 - m) * ((n : ℝ) * Real.sqrt 2 + m)
          = 2 * (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by ring_nf; rw [hs]
      linarith
    have hsum : (n : ℝ) * Real.sqrt 2 + m ≤ 3 * n := by nlinarith
    have hf0 : 0 ≤ (n : ℝ) * Real.sqrt 2 - m := by linarith
    nlinarith
  obtain ⟨n, hn⟩ := h (Real.sqrt 2) irrational_sqrt_two (1 / 10) (by norm_num) (1 / 20) (by norm_num)
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · norm_num at hn
  · have := key n hn1
    rw [abs_lt] at hn
    linarith [hn.2]
