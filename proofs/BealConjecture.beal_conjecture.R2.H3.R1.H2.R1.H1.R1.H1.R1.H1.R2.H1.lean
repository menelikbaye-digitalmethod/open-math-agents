import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R2
-- Credit: @Anthial

/-! Sign island of the classical descent: for a primitive solution of
`x^3 + y^3 = z^5` with `0 < x + y`, the fifth power is a product
`z^5 = (x+y)(x^2 - xy + y^2)` of two positive factors: `2(x^2 - xy + y^2) =
(x-y)^2 + x^2 + y^2` is a sum of squares vanishing only at `x = y = 0`, where
`x + y = 0` contradicts the hypothesis. Hence `z^5 > 0`, so `z > 0`. -/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro x y z hxy hxz hyz heq hs
  have h1 : x^3 + y^3 = (x + y) * (x^2 - x * y + y^2) := by ring
  have h2 : 0 < x^2 - x * y + y^2 := by
    by_contra hle
    have h7 : (x - y)^2 + x^2 + y^2 = 2 * (x^2 - x * y + y^2) := by ring
    have h8 : x = 0 := by nlinarith
    have h9 : y = 0 := by nlinarith
    have h10 : x + y = 0 := by
      rw [h8, h9]
      norm_num
    linarith
  have h3 : 0 < (x + y) * (x^2 - x * y + y^2) := mul_pos hs h2
  rw [← h1, heq] at h3
  by_contra hz
  have hz' : z ≤ 0 := by omega
  have hneg : z ^ 5 ≤ 0 := by
    have h1' : z ^ 5 = z * (z ^ 2) ^ 2 := by ring
    rw [h1']
    exact mul_nonpos_of_nonpos_of_nonneg hz' (sq_nonneg _)
  linarith
