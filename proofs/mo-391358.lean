import OMAStatements.S_mo_391358

open OMA.S_mo_391358
open Real
theorem OMA.solution : type_of% @OMA.S_mo_391358.main := by
  constructor
  · intro p q hp hpq
    have hq : 0 < q := hp.trans hpq
    simp only [moment, abs_one, abs_zero, one_rpow, zero_rpow hp.ne', zero_rpow hq.ne', add_zero]
    exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (one_div_lt_one_div_of_lt hp hpq)
  · intro r
    constructor
    · intro h
      by_contra! bad
      let x := (r^4+1)/(6*r^2-2) + 1
      have hd : 0 < 6*r^2-2 := by linarith
      have hx : 1 ≤ x := by dsimp [x]; have := div_nonneg (show 0 ≤ r^4+1 by positivity) hd.le; linarith
      have hxm : (6*r^2-2)*x = r^4+1+(6*r^2-2) := by dsimp [x]; field_simp <;> ring
      have hs := h x 1
      dsimp [noise] at hs
      nlinarith [mul_nonneg hd.le (show 0 ≤ x*(x-1) by positivity)]
    · intro h m d
      dsimp [noise]
      have h2 : r^2 ≤ 1 := by linarith [sq_nonneg r]
      have h4 : r^4 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h2)]
      nlinarith [mul_nonneg (show 0 ≤ 1-3*r^2 by linarith) (mul_nonneg (sq_nonneg m) (sq_nonneg d)),
        mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ d^4 by positivity)]
