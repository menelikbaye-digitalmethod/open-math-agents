import OMAStatements.S_mo_301710
import Mathlib
open CategoryTheory OMA.S_mo_301710
universe u
private theorem transfer {C D : Type u} [Category.{u} C] [Category.{u} D] (V : MorphismProperty C) (F : C ⥤ D) (h : V.IsInvertedBy F) {X Y : C} (f : X ⟶ Y) (hf : sat V f) : IsIso (F.map f) := by
  let _ : IsIso (V.Q.map f) := hf
  exact (NatIso.isIso_map_iff (Localization.fac F h V.Q) f).mp ((Localization.lift F h V.Q).map_isIso _)

theorem OMA.solution : type_of% @OMA.S_mo_301710.main := by
  intro C _ W _
  have eqn : W_inf W = ⨅ n, sat (W n) := by
    funext X Y f
    apply propext
    rw [MorphismProperty.iInf_iff]
    constructor
    · intro h n
      exact h _ (W n).Q ⟨n, Localization.inverts _ _⟩
    · intro h D _ F ⟨n, hn⟩
      exact transfer _ F hn f (h n)
  refine ⟨eqn, ?_⟩
  rw [← eqn]
  funext X Y f
  apply propext
  constructor
  · intro hf D _ F hF
    exact transfer (W_inf W) F (fun _ _ g hg => hg D F hF) f hf
  · exact Localization.inverts (W_inf W).Q (W_inf W) f
