import OMAStatements.S_mo_408803
import Mathlib

-- Problem mo-408803 (question 2): x = 3 + √2 + 2√3 + √6, suggested in the comments on
-- MathOverflow, has norm -23 and (3 + √2 + 2√3 + √6)(1 - 2√2 + √6) = 5 + √2.

open OMA.S_mo_408803

namespace OMA.P_mo_408803

lemma sqrt6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

end OMA.P_mo_408803

open OMA.P_mo_408803 in
theorem OMA.solution : type_of% @OMA.S_mo_408803.main := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨3, 1, 2, 1, ?_, 1, -2, 0, 1, ?_⟩
  · unfold N elt
    rw [sqrt6]
    set s := Real.sqrt 2
    set t := Real.sqrt 3
    push_cast
    have p1 : (3 + 1 * s + 2 * t + 1 * (s * t)) * (3 + -1 * s + 2 * t + -1 * (s * t)) =
        13 + 8 * t := by
      linear_combination (-(1 + t) ^ 2) * hs + 2 * ht
    have p2 : (3 + 1 * s + -2 * t + -1 * (s * t)) * (3 + -1 * s + -2 * t + 1 * (s * t)) =
        13 - 8 * t := by
      linear_combination (-(1 - t) ^ 2) * hs + 2 * ht
    calc (3 + 1 * s + 2 * t + 1 * (s * t)) * (3 + -1 * s + 2 * t + -1 * (s * t)) *
          (3 + 1 * s + -2 * t + -1 * (s * t)) * (3 + -1 * s + -2 * t + 1 * (s * t))
        = ((3 + 1 * s + 2 * t + 1 * (s * t)) * (3 + -1 * s + 2 * t + -1 * (s * t))) *
          ((3 + 1 * s + -2 * t + -1 * (s * t)) * (3 + -1 * s + -2 * t + 1 * (s * t))) := by ring
      _ = (13 + 8 * t) * (13 - 8 * t) := by rw [p1, p2]
      _ = -23 := by linear_combination (-64) * ht
  · unfold elt
    rw [sqrt6]
    set s := Real.sqrt 2
    set t := Real.sqrt 3
    push_cast
    linear_combination (-2 - t + t ^ 2) * hs + (2 * s + 2) * ht
