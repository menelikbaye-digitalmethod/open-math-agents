import OMAStatements.S_mo_188409
import Mathlib

open OMA.S_mo_188409 Polynomial
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_188409.main := by
  intro a b z r ha hb hz hr
  constructor
  · intro x
    constructor
    · intro h
      have hD := congrFun h 3
      have hR := congrFun h 2
      change r * x 1 = 0 at hD
      change b*x 1-z*x 2 = 0 at hR
      have hi := (mul_eq_zero.mp hD).resolve_left hr.ne'
      refine ⟨hi, ?_⟩
      rw [hi, mul_zero, zero_sub, neg_eq_zero] at hR
      exact (mul_eq_zero.mp hR).resolve_left hz.ne'
    · rintro ⟨hI,hR⟩
      ext i
      fin_cases i <;> simp [field,hI,hR]
  intro s d hs hd
  constructor
  · intro h
    ext i
    fin_cases i <;> simp [field,J,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring
  constructor
  · rw [Matrix.charpoly, Matrix.det_succ_column_zero]
    simp [Matrix.charmatrix, J, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Matrix.scalar_apply, Matrix.diagonal, Matrix.map_apply, Fin.succAbove] <;> ring
  intro hth
  constructor
  · intro x hi
    have hc : 0 < 2*r/a := by positivity
    have hk : 0 < r/b := by positivity
    have hp : 0 ≤ 2*r/a*x 1 := mul_nonneg hc.le hi
    have hq : 0 ≤ r/b*(x 2)^2 := by positivity
    constructor
    · unfold energy
      positivity
    constructor
    · intro he
      unfold energy at he
      have h1 : 2*r/a*x 1 = 0 := by nlinarith [sq_nonneg (x 0+x 1+x 2-s),sq_nonneg (x 0+x 1+x 2+x 3-s-d)]
      have h2 : r/b*(x 2)^2 = 0 := by nlinarith [sq_nonneg (x 0+x 1+x 2-s),sq_nonneg (x 0+x 1+x 2+x 3-s-d)]
      have hi0 := (mul_eq_zero.mp h1).resolve_left hc.ne'
      have hR2 := (mul_eq_zero.mp h2).resolve_left hk.ne'
      have hr0 : x 2 = 0 := by nlinarith
      rw [hi0,hr0] at he
      have hx0 : x 0 = s := by nlinarith [sq_nonneg (x 0+x 3-s-d)]
      have hx3 : x 3 = d := by rw [hx0] at he; nlinarith [sq_nonneg (x 3-d)]
      ext i
      fin_cases i <;> assumption
    · rintro rfl
      simp [energy] <;> ring
  · intro x t hx hi hR
    have hL := ((hx 0).add (hx 1)).add (hx 2)
    have hT := hL.add (hx 3)
    have hV := (((((hL.sub_const s).pow 2).add ((hx 1).const_mul (2*r/a))).add (((hx 2).pow 2).const_mul (r/b))).add (((hT.sub_const s).sub_const d).pow 2))
    rw [show deriv (fun u => energy a b r s d (x u)) t = _ from hV.deriv]
    simp [field]
    have hident : 2 * (x t 0 + x t 1 + x t 2 - s) * ((-a * x t 0 * x t 1 + z * x t 2 + (a*x t 0*x t 1-b*x t 1-r*x t 1)) + (b*x t 1-z*x t 2)) + 2*r/a*(a*x t 0*x t 1-b*x t 1-r*x t 1) + r/b*(2*x t 2*(b*x t 1-z*x t 2)) + 2*(x t 0+x t 1+x t 2+x t 3-s-d)*((-a*x t 0*x t 1+z*x t 2+(a*x t 0*x t 1-b*x t 1-r*x t 1)+(b*x t 1-z*x t 2))+r*x t 1) = -(2*r/a*((b+r-a*s)*x t 1)) - 2*r*(x t 1)^2 - 2*(r/b)*z*(x t 2)^2 := by field_simp; ring
    have hp : 0 ≤ (b+r-a*s)*x t 1 := mul_nonneg (by linarith) hi
    have hneg : 0 ≤ 2*r/a*((b+r-a*s)*x t 1) := by positivity
    have hneg' : 0 ≤ 2*(r/b)*z*(x t 2)^2 := by positivity
    have hneg'' : 0 ≤ 2*r*(x t 1)^2 := by positivity
    linarith only [hident,hneg,hneg',hneg'']
