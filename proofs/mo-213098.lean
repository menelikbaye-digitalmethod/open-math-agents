import OMAStatements.S_mo_213098
import Mathlib
open OMA.S_mo_213098
open scoped ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_213098.main := by
  let s := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  let T : F → F := fun f p => - f (s p)
  have hd (f : F) (hf : ContDiff ℝ ∞ f) (p : P) : fderiv ℝ (T f) p = -((fderiv ℝ f (s p)).comp s) := by
    exact (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp p s.hasFDerivAt).neg).fderiv
  have h1 : T 1 ≠ 1 := by
    intro h
    have := congrFun h (0 : P)
    norm_num [T] at this
  refine ⟨T, fun f hf => (hf.comp s.contDiff).neg, ?_, ?_, ?_, ?_, h1, ?_⟩
  · intro f
    funext p
    simp [T,s]
  · intro f g
    funext p
    simp [T]
    linarith
  · intro a f
    funext p
    simp [T]
  · intro f g hf hg
    funext p
    change -(bracket f g (s p)) = bracket (T f) (T g) p
    rw [bracket, bracket, hd f hf, hd g hg]
    simp [s, ContinuousLinearMap.comp_apply]
    <;> ring
  · rintro ⟨h,hh⟩
    exact h1 (hh 1 contDiff_const)
