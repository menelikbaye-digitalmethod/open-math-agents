import OMAStatements.S_mo_371576
import Mathlib
open CategoryTheory
open OMA.S_mo_371576

theorem OMA.solution : type_of% @OMA.S_mo_371576.main := by
  intro C D _ _ F G H α β
  have compFill : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (l : F.obj Y ⟶ G.obj X)
      (m : G.obj Y ⟶ H.obj X), Fills α f l → Fills β f m →
      Fills (α ≫ β) f (l ≫ G.map f ≫ m) := by
    intro X Y f l m hl hm
    rcases hl with ⟨hl₁, hl₂⟩
    rcases hm with ⟨hm₁, hm₂⟩
    constructor
    · simp only [NatTrans.comp_app, hm₁, ← Category.assoc, hl₁]
    · simp only [NatTrans.comp_app, Category.assoc, hm₂]
      rw [← Category.assoc, hl₂]
  refine ⟨?_, compFill, ?_, ?_, ?_⟩
  · intro h X Y f
    letI := h f
    let sq : CommSq (α.app X) (F.map f) (G.map f) (α.app Y) :=
      ⟨(α.naturality f).symm⟩
    letI := HasLiftingProperty.sq_hasLift sq
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro ha hb X Y f
    obtain ⟨l, hl⟩ := ha f
    obtain ⟨m, hm⟩ := hb f
    exact ⟨_, compFill f l m hl hm⟩
  · constructor
    · intro h X Y f
      obtain ⟨l, hl, hr⟩ := h f
      exact ⟨⟨l, hl, hr⟩⟩
    · intro h X Y f
      letI := h f
      exact ⟨inv (F.map f), by simp [Fills]⟩
  · intro h X Y f
    letI := h f
    refine ⟨inv (F.map f) ≫ α.app X, ?_, ?_⟩
    · constructor
      · simp
      · rw [Category.assoc, ← α.naturality f]
        simp
    · intro l hl
      calc
        l = inv (F.map f) ≫ (F.map f ≫ l) := by simp
        _ = inv (F.map f) ≫ α.app X := by rw [hl.1]
