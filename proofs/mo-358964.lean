import OMAStatements.S_mo_358964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358964.main := by
  intro xf yf a ha hf x y
  have h1 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) ^ 2 = (x - xf) ^ 2 + (y - yf) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs : Real.sqrt (xf ^ 2 + yf ^ 2) ^ 2 = xf ^ 2 + yf ^ 2 := Real.sq_sqrt (by positivity)
  set r1 := Real.sqrt (x ^ 2 + y ^ 2) with hr1
  set r2 := Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) with hr2
  set s := Real.sqrt (xf ^ 2 + yf ^ 2) with hsdef
  have r1nn : 0 ≤ r1 := Real.sqrt_nonneg _
  have r2nn : 0 ≤ r2 := Real.sqrt_nonneg _
  have snn : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s < 2 * a := by nlinarith
  have hcs : xf * x + yf * y ≤ s * r1 := by
    have hsq : (s * r1) ^ 2 = (xf ^ 2 + yf ^ 2) * (x ^ 2 + y ^ 2) := by rw [mul_pow, hs, h1]
    have : (xf * x + yf * y) ^ 2 ≤ (s * r1) ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (xf * y - yf * x)]
    have hp : 0 ≤ s * r1 := mul_nonneg snn r1nn
    nlinarith
  have hcs' : -(s * r1) ≤ xf * x + yf * y := by
    have hsq : (s * r1) ^ 2 = (xf ^ 2 + yf ^ 2) * (x ^ 2 + y ^ 2) := by rw [mul_pow, hs, h1]
    have : (xf * x + yf * y) ^ 2 ≤ (s * r1) ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (xf * y - yf * x)]
    have hp : 0 ≤ s * r1 := mul_nonneg snn r1nn
    nlinarith
  have hP : OMA.S_mo_358964.P xf yf x y a =
      16 * a ^ 2 * r1 ^ 2 - (4 * a ^ 2 + 2 * (xf * x + yf * y) - (xf ^ 2 + yf ^ 2)) ^ 2 := by
    unfold OMA.S_mo_358964.P; rw [h1]; ring
  rw [hP]
  constructor
  · intro h
    have hfac : (4 * a * r1 - (4 * a ^ 2 + 2 * (xf * x + yf * y) - (xf ^ 2 + yf ^ 2))) *
        (4 * a * r1 + (4 * a ^ 2 + 2 * (xf * x + yf * y) - (xf ^ 2 + yf ^ 2))) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with hk | hk
    · have hr1le : r1 ≤ 2 * a := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hsa.le) r1nn]
      have e : (x - xf) ^ 2 + (y - yf) ^ 2 = (2 * a - r1) ^ 2 := by
        nlinarith
      have : r2 = 2 * a - r1 := by
        rw [hr2, e]; exact Real.sqrt_sq (by linarith)
      linarith
    · exfalso
      nlinarith [mul_nonneg (sub_nonneg.mpr hsa.le) r1nn]
  · intro h
    have hr2' : r2 = 2 * a - r1 := by linarith
    have hk : 4 * a * r1 = 4 * a ^ 2 + 2 * (xf * x + yf * y) - (xf ^ 2 + yf ^ 2) := by
      rw [hr2'] at h2; linear_combination h1 - h2
    linear_combination (4 * a * r1 + (4 * a ^ 2 + 2 * (xf * x + yf * y) - (xf ^ 2 + yf ^ 2))) * hk
