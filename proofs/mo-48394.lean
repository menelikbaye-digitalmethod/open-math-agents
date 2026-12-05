import OMAStatements.S_mo_48394
import Mathlib

open OMA.S_mo_48394

theorem OMA.solution : type_of% @OMA.S_mo_48394.main := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have key : ∀ x y : ℝ, (1 + Real.sqrt 5) / 2 *
      (((3 + Real.sqrt 5) / 2) * (x ^ 2 + y ^ 2) - ((x + y) ^ 2 + y ^ 2)) =
      ((1 + Real.sqrt 5) / 2 * x - y) ^ 2 := by
    intro x y
    linear_combination (y ^ 2 / 4) * hs
  refine ⟨fun x y => ?_, ⟨1, (1 + Real.sqrt 5) / 2, by positivity, ?_⟩, fun a b h => ?_⟩
  · nlinarith [key x y, sq_nonneg ((1 + Real.sqrt 5) / 2 * x - y)]
  · have := key 1 ((1 + Real.sqrt 5) / 2)
    have hpos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
    have h0 : (1 + Real.sqrt 5) / 2 * (1 : ℝ) - (1 + Real.sqrt 5) / 2 = 0 := by ring
    rw [h0] at this
    have := (mul_eq_zero.mp (this.trans (by ring))).resolve_left hpos.ne'
    linarith
  · have k := key a b
    rw [h, sub_self, mul_zero] at k
    have hb : (1 + Real.sqrt 5) / 2 * a = b := by nlinarith [sq_nonneg ((1 + Real.sqrt 5) / 2 * (a : ℝ) - b)]
    by_cases ha : a = 0
    · subst ha
      refine ⟨rfl, ?_⟩
      exact_mod_cast (by simpa using hb.symm : (b : ℝ) = 0)
    · exfalso
      have hirr : Irrational (Real.sqrt 5) := Nat.prime_five.irrational_sqrt
      apply hirr.ne_rat ((2 * b - a) / a)
      have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      push_cast
      field_simp
      linarith
