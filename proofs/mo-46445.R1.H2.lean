import OMAReductions.R_mo_46445_R1
import Mathlib

open Real Set

theorem OMA.solution : OMA.R_mo_46445_R1.H2 := fun a b c t ht h => by
  simp_rw [cot_eq_cos_div_sin]
  have d : ∀ x ∈ Ioo a b, HasDerivAt (fun y => cos ((y + c) * t) / sin ((y + c) * t)) (-(t / sin ((x + c) * t) ^ 2)) x := fun x hx => by
    have I := ((hasDerivAt_id' x).add_const c).mul_const t
    exact (I.cos.div I.sin (h x hx)).congr_deriv (by linear_combination -t / sin ((x + c) * t) ^ 2 * sin_sq_add_cos_sq ((x + c) * t))
  refine strictAntiOn_of_deriv_neg (convex_Ioo a b) (fun x hx => (d x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(d x hx).deriv, neg_lt_zero]
  exact div_pos ht (by positivity [h x hx])
