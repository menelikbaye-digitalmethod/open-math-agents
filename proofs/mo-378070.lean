import OMAStatements.S_mo_378070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378070.main := by
  intro H₁ H₀ F _ _ _ _ _ _ _ _ J d N A P B mean constant hN hJ hB hP
  let e := ContinuousLinearEquiv.ofBijective N
    (LinearMap.ker_eq_bot.mpr hN.1)
    (LinearMap.range_eq_top.mpr hN.2)
  let Rstar : H₀ →L[ℝ] F := d.comp e.symm.toContinuousLinearMap
  have hR (u : H₁) : Rstar (N u) = d u := by
    change d (e.symm (e u)) = d u
    rw [e.symm_apply_apply]
  refine ⟨Rstar, hR, ?_⟩
  let K : H₀ →L[ℝ] H₀ := (B.comp J).comp P + constant.comp mean
  have hK₁ : IsCompactOperator ((B.comp J).comp P) := (hJ.clm_comp B).comp_clm P
  have hK₂ : IsCompactOperator (constant.comp mean) :=
    ((isCompactOperator_id : IsCompactOperator (@id ℝ)).clm_comp constant).comp_clm mean
  have hK : IsCompactOperator K := hK₁.add hK₂
  have hKx (x : H₀) : K x = N (P x) + x := by
    have hb := congrArg (fun f : H₁ →L[ℝ] H₀ => f (P x)) hB
    have hp := congrArg (fun f : H₀ →L[ℝ] H₀ => f x) hP
    change N (P x) + A (P x) = B (J (P x)) at hb
    change A (P x) = x - constant (mean x) at hp
    change B (J (P x)) + constant (mean x) = N (P x) + x
    rw [← hb, hp, add_assoc, sub_add_cancel]
  have hcomp : IsCompactOperator (Rstar.comp K) := hK.clm_comp Rstar
  have heq : Rstar.comp K = Rstar + d.comp P := by
    apply ContinuousLinearMap.ext
    intro x
    change Rstar (K x) = Rstar x + d (P x)
    rw [hKx, map_add, hR, add_comm]
  rw [← heq]
  exact hcomp
