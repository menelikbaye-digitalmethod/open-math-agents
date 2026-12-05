import OMAStatements.S_mo_360847
import Mathlib

open OMA.S_mo_360847

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360847.main) := by
  rintro ⟨e⟩
  let a (z : ℂ) : X := ⟨(z, 0), mul_zero z⟩
  let b (z : ℂ) : X := ⟨(0, z), zero_mul z⟩
  have ha : Continuous a := (continuous_id.prodMk continuous_const).subtype_mk _
  have hb : Continuous b := (continuous_const.prodMk continuous_id).subtype_mk _
  have hz : a 0 = b 0 := rfl
  have hzero (f : supportedSections) : f = 0 := by
    have hh (c : ℂ → X) (hc : Continuous c) (z : ℂ) : f.val (c z) = f.val (c 0) :=
      f.val.isLocallyConstant.apply_eq_of_isPreconnected (isPreconnected_univ.image c hc.continuousOn) ⟨z, Set.mem_univ z, rfl⟩ ⟨0, Set.mem_univ 0, rfl⟩
    have hb1 : f.val (b 1) = 0 := f.property (b 1) (by change (1 : ℂ) ≠ 0; exact one_ne_zero)
    have hb0 : f.val (b 0) = 0 := (hh b hb 1).symm.trans hb1
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    change f.val x = 0
    rcases mul_eq_zero.mp x.property with h | h
    · have he : x = b x.val.2 := Subtype.ext (Prod.ext h rfl)
      exact (congrArg f.val he).trans ((hh b hb _).trans hb0)
    · have he : x = a x.val.1 := Subtype.ext (Prod.ext rfl h)
      exact (congrArg f.val he).trans ((hh a ha _).trans ((congrArg f.val hz).trans hb0))
  have he : (LocallyConstant.const Z (1 : ℤ)) = 0 := by
    simpa using congrArg e (hzero (e.symm (LocallyConstant.const Z (1 : ℤ))))
  have hn := congrArg (fun f : LocallyConstant Z ℤ => f ⟨a 0, rfl⟩) he
  exact one_ne_zero hn
