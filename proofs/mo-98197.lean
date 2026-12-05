import OMAStatements.S_mo_98197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98197.main := by
  intro S hS hdet
  have h01 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS 0) 1
  have h02 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS 0) 2
  have h12 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS 1) 2
  rw [Matrix.det_fin_three] at hdet
  rw [h01, h02, h12] at hdet
  unfold OMA.S_mo_98197.q0
  set a := S 0 0
  set b := S 1 1
  set c := S 2 2
  set x := S 0 1
  set y := S 1 2
  set z := S 0 2
  by_contra h
  push Not at h
  have h3 : a*b - x^2 > 0 := by nlinarith [sq_nonneg (c-b-a), sq_nonneg y, sq_nonneg z]
  have ha : a ≠ 0 := by
    intro h0
    rw [h0] at h3
    nlinarith [sq_nonneg x]
  have key : a^2 * (a*b-x^2)^2 * ((a + b + c) ^ 2 - 4 * (a * b - x ^ 2 + c * b - y ^ 2 + a * c - z ^ 2))
      = ((a^2+x^2+z^2)*(a*b-x^2)-(a*b-x^2)^2-(a*y-x*z)^2)^2+4*(a*b-x^2)*(x*(a*b-x^2)+z*(a*y-x*z))^2 := by
    linear_combination (a^2*(-2*a^2*b - 2*a*b^2 + a*b*c + 2*a*x^2 + a*y^2 + 2*b*x^2 + b*z^2 - c*x^2 - 2*x*y*z)) * hdet
  have hpos : 0 < a^2 * (a*b-x^2)^2 := by positivity
  have hr : 0 ≤ ((a^2+x^2+z^2)*(a*b-x^2)-(a*b-x^2)^2-(a*y-x*z)^2)^2+4*(a*b-x^2)*(x*(a*b-x^2)+z*(a*y-x*z))^2 := by
    have := h3.le
    positivity
  have : a^2 * (a*b-x^2)^2 * ((a + b + c) ^ 2 - 4 * (a * b - x ^ 2 + c * b - y ^ 2 + a * c - z ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg hpos h
  linarith
