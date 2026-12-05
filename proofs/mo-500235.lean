import OMAStatements.S_mo_500235
import Mathlib

open Set Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_500235.main := by
  intro N M F E _ _ _ _ _ _ _ _ _ _ _ _ U V f a φ hU _ hfV _ hf ha hφ hinj him
  classical
  let D := fderiv ℝ f
  let B := fun x => (a (f x)).comp (φ x)
  have hD : ContDiffOn ℝ ∞ D U := hf.fderiv_of_isOpen hU (by simp)
  have hB : ContDiffOn ℝ ∞ B U := (ha.comp hf hfV).clm_comp hφ
  have leftInv (x : N) (hx : x ∈ U) : ∃ R : M →L[ℝ] N, ∀ v, R (D x v) = v := by
    obtain ⟨r, hr⟩ := (D x).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hinj x hx))
    exact ⟨r.toContinuousLinearMap, fun v => LinearMap.congr_fun hr v⟩
  let R := fun x => if hx : x ∈ U then (leftInv x hx).choose else 0
  have hR (x) (hx : x ∈ U) (v) : R x (D x v) = v := by
    simpa [R, hx] using (leftInv x hx).choose_spec v
  let L := fun x => (R x).comp (B x)
  have hL (x) (hx : x ∈ U) (v) : D x (L x v) = B x v := by
    obtain ⟨w, hw⟩ := him x hx v
    change D x w = B x v at hw
    change D x (R x (B x v)) = B x v
    rw [← hw, hR x hx]
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    let G := fun y => (R x).comp (D y)
    have hxu := hU.mem_nhds hx
    have hg : ContDiffAt ℝ ∞ G x := contDiffAt_const.clm_comp (hD.contDiffAt hxu)
    have he : (ContinuousLinearEquiv.refl ℝ N : N →L[ℝ] N) = G x := by ext v; exact (hR x hx v).symm
    haveI : CompleteSpace N := FiniteDimensional.complete ℝ N
    have hi := contDiffAt_map_inverse (n := ∞) (ContinuousLinearEquiv.refl ℝ N)
    rw [he] at hi
    have hs : ContDiffAt ℝ ∞ (fun y => (G y).inverse.comp ((R x).comp (B y))) x :=
      (hi.comp x hg).clm_comp (contDiffAt_const.clm_comp (hB.contDiffAt hxu))
    apply ContDiffAt.contDiffWithinAt
    apply hs.congr_of_eventuallyEq
    have hev : ∀ᶠ y in 𝓝 x, (G y).IsInvertible := hg.continuousAt.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, he⟩)
    filter_upwards [hev, hxu] with y hy hyU
    ext v
    symm
    apply hy.inverse_apply_eq.mpr
    exact congrArg (fun w => R x w) (hL y hyU v).symm
  · intro x hx v w
    exact ⟨fun hw => hinj x hx (hw.trans (hL x hx v).symm), fun hw => hw ▸ hL x hx v⟩
