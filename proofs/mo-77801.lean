import OMAStatements.S_mo_77801
import Mathlib
open OMA.S_mo_77801
theorem OMA.solution : type_of% @OMA.S_mo_77801.main := by
  intro g b _ hb u
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y⟩
    constructor
    · rintro ⟨h,k⟩
      have hx := k 1
      simp at hx
      change y - g = 0 at h
      exact Prod.ext hx (sub_eq_zero.mp h)
    · rintro h
      cases h
      simp [Tangent, guideAccel, Chetaev]
  · rintro ⟨x,y⟩
    constructor
    · rintro ⟨h,k⟩
      exact Prod.ext k (sub_eq_zero.mp h)
    · rintro h
      cases h
      simp [Tangent, guideAccel]
  · intro hu
    have hn : -b*u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb.ne') hu
    refine ⟨fun h => hn (by simpa using h 1), fun h => hn (congrArg Prod.fst h), ?_⟩
    rw [mul_assoc]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (mul_self_pos.mpr hu)
