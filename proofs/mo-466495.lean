import OMAStatements.S_mo_466495
import Mathlib
open CategoryTheory Opposite
open OMA.S_mo_466495
universe u
theorem OMA.solution : type_of% @OMA.S_mo_466495.main := by
  intro C D _ _ W F L π
  let t := universalMap W F L π
  have ht (X : D) (f : X ⟶ L) (α : W ⟶ homDiagram F X) :
      t.app (op X) f = α ↔ ∀ c w, f ≫ π.app c w = α.app c w := by
    constructor
    · intro h c w
      exact congrArg (fun β => β.app c w) h
    · intro h
      change (show W ⟶ homDiagram F X from t.app (op X) f) = α
      ext c w
      exact h c w
  constructor
  · intro h
    have hb (X : Dᵒᵖ) : Function.Bijective (t.app X) := by
      constructor
      · intro f g hfg
        obtain ⟨k, hk, hu⟩ := h X.unop (t.app X f)
        have hf := hu f ((ht X.unop f _).mp rfl)
        have hg := hu g ((ht X.unop g _).mp hfg.symm)
        exact hf.trans hg.symm
      · intro α
        obtain ⟨f, hf, _⟩ := h X.unop α
        exact ⟨f, (ht X.unop f α).mpr hf⟩
    haveI (X : Dᵒᵖ) : IsIso (t.app X) := (isIso_iff_bijective _).mpr (hb X)
    haveI : IsIso t := NatIso.isIso_of_isIso_app t
    exact ⟨asIso t, rfl⟩
  · rintro ⟨e, he⟩ X α
    have hb : Function.Bijective (t.app (op X)) := by
      dsimp only [t]
      rw [← he]
      exact (isIso_iff_bijective _).mp inferInstance
    obtain ⟨f, hf⟩ := hb.surjective α
    refine ⟨f, (ht X f α).mp hf, ?_⟩
    intro g hg
    apply hb.injective
    exact ((ht X g α).mpr hg).trans hf.symm
