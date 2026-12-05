import OMAStatements.S_mo_355217
import Mathlib
open OMA.S_mo_355217

theorem OMA.solution : type_of% @OMA.S_mo_355217.main := by
  constructor
  · intro B V _ _ _ _ A C p a x v u b hu hb hp
    constructor
    · intro s t hs ht
      have h := hs.hasFDerivAt.comp x hp.hasFDerivAt
      have h₁ := (hb.hasFDerivAt.clm_apply ht.hasFDerivAt).fderiv
      simp only [cov, h.fderiv, h₁, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Function.comp_apply, pull, and_self]
    · have defect (g : B → V) (hg : DifferentiableAt ℝ g x) :
          cov C (fun y => u y (g y)) x v - u x (cov (pull A p) g x v) =
            fderiv ℝ u x v (g x) + C x v (u x (g x)) - u x (pull A p x v (g x)) := by
        rw [cov, (hu.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv, cov]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add]
        abel
      refine ⟨defect, ?_⟩
      constructor
      · intro h w
        have hd := defect (fun _ => w) (differentiableAt_const w)
        rw [h (fun _ => w) (differentiableAt_const w), sub_self] at hd
        exact sub_eq_zero.mp hd.symm
      · intro h g hg
        exact sub_eq_zero.mp ((defect g hg).trans (sub_eq_zero.mpr (h (g x))))
  · refine ⟨Equiv.neg ℝ, fun y => y + 1, 0, 1, contDiff_id.neg, contDiff_id.neg,
      contDiff_id.add contDiff_const, ?_⟩
    let A : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ w => w • ContinuousLinearMap.id ℝ ℝ
    change cov (pull A (fun y => -y)) (fun y => -y + 1) 0 1 ≠ cov (pull A (fun y => -y)) (fun y => y + 1) 0 1 ∧
      cov A (fun y => y + 1) 0 1 ≠ cov A (fun y => -y + 1) 0 1 ∧
      cov A (fun y => -y + 1) 0 1 ≠ cov (pull A (fun y => -y)) (fun y => -y + 1) 0 1
    have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)
    have hn : HasFDerivAt (fun y : ℝ => -y) (-ContinuousLinearMap.id ℝ ℝ) 0 := hi.neg
    have h₁ : HasFDerivAt (fun y : ℝ => y + 1) (ContinuousLinearMap.id ℝ ℝ) 0 := hi.add_const 1
    have h₂ : HasFDerivAt (fun y : ℝ => -y + 1) (-ContinuousLinearMap.id ℝ ℝ) 0 := hn.add_const 1
    norm_num [cov, pull, A, hn.fderiv, h₁.fderiv, h₂.fderiv]
