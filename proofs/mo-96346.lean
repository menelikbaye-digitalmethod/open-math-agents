import OMAStatements.S_mo_96346
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l hfull hfaith adj G hG
  have hr_lim : PreservesLimitsOfSize.{0, 0} r := adj.rightAdjoint_preservesLimits
  have hr_fin : PreservesFiniteLimits r := ⟨fun _ _ _ => inferInstance⟩
  have hrG : PreservesFiniteLimits (r ⋙ G) := comp_preservesFiniteLimits r G
  constructor
  · intro hiso
    let e : (r ⋙ G) ≅ ((r ⋙ G) ⋙ l) ⋙ r :=
      NatIso.ofComponents (fun X => asIso (adj.unit.app (G.obj (r.obj X)))) fun {X Y} f => by
        simp [Functor.comp_obj, Functor.comp_map]
    have hcomp : PreservesFiniteLimits (((r ⋙ G) ⋙ l) ⋙ r) :=
      preservesFiniteLimits_of_natIso e
    exact ⟨fun _ _ _ => preservesLimitsOfShape_of_reflects_of_preserves ((r ⋙ G) ⋙ l) r⟩
  · intro hl
    exact comp_preservesFiniteLimits (r ⋙ G) l
