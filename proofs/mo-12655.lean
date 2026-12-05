import OMAStatements.S_mo_12655
import Mathlib
open CategoryTheory OMA.S_mo_12655

theorem OMA.solution : type_of% @OMA.S_mo_12655.main := by
  intro A _ B _ F L R adjL adjR D M D' M' ep' ei' dc mc fd fm ld rm hEpi hMono
  have hLProj : ∀ Y, IsProjective D' Y → IsProjective D (L.obj Y) := by
    intro Y hy X Z f hf g
    obtain ⟨s, hs⟩ := hy (F.map f) (fd f hf) (adjL.homEquiv Y Z g)
    refine ⟨(adjL.homEquiv Y X).symm s, ?_⟩
    apply (adjL.homEquiv Y Z).injective
    rw [adjL.homEquiv_naturality_right, Equiv.apply_symm_apply, hs]
  have hRInj : ∀ Y, IsInjective M' Y → IsInjective M (R.obj Y) := by
    intro Y hy X Z f hf g
    obtain ⟨r, hr⟩ := hy (F.map f) (fm f hf) ((adjR.homEquiv X Y).symm g)
    refine ⟨adjR.homEquiv Z Y r, ?_⟩
    apply (adjR.homEquiv X Y).symm.injective
    rw [adjR.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, hr]
  have cover (X : A) : ∃ Y, IsProjective D' Y ∧ ∃ e : L.obj Y ⟶ X, D e := by
    obtain ⟨Y, hy, f, hf⟩ := ep' (F.obj X)
    exact ⟨Y, hy, L.map f ≫ adjL.counit.app X, dc _ _ (ld _ hf) (hEpi X)⟩
  have hull (X : A) : ∃ Y, IsInjective M' Y ∧ ∃ i : X ⟶ R.obj Y, M i := by
    obtain ⟨Y, hy, f, hf⟩ := ei' (F.obj X)
    exact ⟨Y, hy, adjR.unit.app X ≫ R.map f, mc _ _ (hMono X) (rm _ hf)⟩
  have hp : ∀ X : A, IsProjective D X ↔ RetractClosure L (IsProjective D') X := by
    intro X
    constructor
    · intro hX
      obtain ⟨Y, hy, e, he⟩ := cover X
      obtain ⟨s, hs⟩ := hX e he (𝟙 X)
      exact ⟨Y, hy, s, e, hs⟩
    · rintro ⟨Y, hy, i, r, hir⟩ U V f hf g
      obtain ⟨h, hh⟩ := hLProj Y hy f hf (r ≫ g)
      refine ⟨i ≫ h, ?_⟩
      rw [Category.assoc, hh, ← Category.assoc, hir, Category.id_comp]
  have hi : ∀ X : A, IsInjective M X ↔ RetractClosure R (IsInjective M') X := by
    intro X
    constructor
    · intro hX
      obtain ⟨Y, hy, i, he⟩ := hull X
      obtain ⟨r, hr⟩ := hX i he (𝟙 X)
      exact ⟨Y, hy, i, r, hr⟩
    · rintro ⟨Y, hy, i, r, hir⟩ U V f hf g
      obtain ⟨h, hh⟩ := hRInj Y hy f hf (g ≫ i)
      refine ⟨h ≫ r, ?_⟩
      rw [← Category.assoc, hh, Category.assoc, hir, Category.comp_id]
  have ep : EnoughProjectives D := by
    intro X
    obtain ⟨Y, hy, e, he⟩ := cover X
    exact ⟨L.obj Y, hLProj Y hy, e, he⟩
  have ei : EnoughInjectives M := by
    intro X
    obtain ⟨Y, hy, i, he⟩ := hull X
    exact ⟨R.obj Y, hRInj Y hy, i, he⟩
  refine ⟨ep, ei, hp, hi, ?_⟩
  constructor
  · intro h X
    exact (hp X).symm.trans ((h.2.2 X).trans (hi X))
  · intro h
    exact ⟨ep, ei, fun X => (hp X).trans ((h X).trans (hi X).symm)⟩
