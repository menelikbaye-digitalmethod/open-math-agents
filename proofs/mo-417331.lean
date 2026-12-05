import OMAStatements.S_mo_417331
import Mathlib
open OMA.S_mo_417331
private theorem energy_map (s : ℕ → H) (T : H →L[ℝ] H) (hs : energy s) :
    energy (fun i => -(T (s i))) := by
  unfold energy at *
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ (hs.mul_left (‖T‖^2))
  intro i
  simp only [norm_neg]
  calc
    _ ≤ (1 + (i : ℝ)^2) * (‖T‖ * ‖s i‖)^2 := by gcongr; exact T.le_opNorm _
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_417331.main := by
  intro b _ r c K hr hc hk A hA
  let B := A.symm.toContinuousLinearMap
  let L : H →L[ℝ] H := -K.comp B
  have hL (f : H) : L f = -(K (B f)) := rfl
  have he (f : H) : A.symm f = f + L f := by
    have h := hA (A.symm f)
    rw [A.apply_symm_apply] at h
    rw [hL]
    change A.symm f = f + -K (A.symm f)
    exact eq_add_neg_of_add_eq h.symm
  have hother (f : H) : L f = -(B (K f)) := by
    have h := congrArg (fun x => A.symm x) (hA f)
    change A.symm (A f) = A.symm (f + K f) at h
    rw [A.symm_apply_apply, map_add] at h
    change L f = -(A.symm (K f))
    have hh : f + L f = f + -(A.symm (K f)) := by
      rw [← he]
      exact eq_add_neg_of_add_eq h.symm
    exact add_left_cancel hh
  refine ⟨_, _, L, energy_map r B.adjoint hr, energy_map c B hc, ⟨?_, ?_⟩, he, ?_⟩
  · intro i f
    rw [hL, inner_neg_right, hk.1, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  · intro j
    rw [hother, hk.2]
  · intro f
    rw [he, add_sub_cancel_left]
    convert b.hasSum_repr (L f) using 2 with i
    rw [HilbertBasis.repr_apply_apply, hL, inner_neg_right, hk.1, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
