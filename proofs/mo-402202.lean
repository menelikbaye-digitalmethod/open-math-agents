import OMAStatements.S_mo_402202
import Mathlib

open CategoryTheory Limits

private theorem covariantEnough (C : Type) [SmallCategory C] :
    EnoughProjectives (C ⥤ ModuleCat.{0} ℚ) := by
  classical
  constructor
  intro V
  let A (c : C) : ModuleCat.{0} ℚ := Projective.over (V.obj c)
  let P (c : C) := (evaluationLeftAdjoint (ModuleCat.{0} ℚ) c).obj (A c)
  let p (c : C) : P c ⟶ V :=
    ((evaluationAdjunctionRight (ModuleCat.{0} ℚ) c).homEquiv (A c) V).symm
      (Projective.π (V.obj c))
  letI (c : C) : Projective (P c) :=
    (evaluationAdjunctionRight (ModuleCat.{0} ℚ) c).map_projective (A c) (by
      dsimp [A]; infer_instance)
  let q : ∐ P ⟶ V := Sigma.desc p
  letI : Epi q := (NatTrans.epi_iff_epi_app q).2 (fun c => by
    let adj := evaluationAdjunctionRight (ModuleCat.{0} ℚ) c
    have h : adj.unit.app (A c) ≫ (p c).app c = Projective.π (V.obj c) := by
      have hh := adj.homEquiv_unit (A c) V (p c)
      change _ = adj.unit.app (A c) ≫ (p c).app c at hh
      rw [← hh]
      exact Equiv.apply_symm_apply _ _
    haveI : Epi ((p c).app c) := epi_of_epi_fac h
    have hq : (Sigma.ι P c).app c ≫ q.app c = (p c).app c := by
      simpa only [NatTrans.comp_app] using congrArg (fun f : P c ⟶ V => f.app c)
        (Sigma.ι_desc p c)
    exact epi_of_epi_fac hq)
  exact ⟨⟨∐ P, q⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_402202.main := by
  intro C inst V
  letI := covariantEnough C
  exact ⟨ProjectiveResolution.of V⟩
