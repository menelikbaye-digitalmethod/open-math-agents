import OMAStatements.S_mo_171961
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_171961

theorem OMA.solution : type_of% @OMA.S_mo_171961.main := by
  intro C inst
  refine ⟨?_, ?_, ?_⟩
  · intro T D K kk j ⟨H⟩ cof ll E F p hpA hpB t
    obtain ⟨k,hk⟩ := cof p.a hpA (j ≫ t.a)
    let i := coprod.desc (j ≫ D.f) (j ≫ D.g)
    let top := coprod.desc (k ≫ E.f) (k ≫ E.g)
    haveI : HasLiftingProperty i p.b := ll p.b hpB
    have sq : CommSq top i p.b t.b := by
      constructor
      apply coprod.hom_ext
      · simp only [top, i, coprod.inl_desc_assoc, Category.assoc, p.cf, t.cf]
        rw [← Category.assoc, hk, Category.assoc]
      · simp only [top, i, coprod.inr_desc_assoc, Category.assoc, p.cg, t.cg]
        rw [← Category.assoc, hk, Category.assoc]
    let b : D.B ⟶ E.B := sq.lift
    have hb : b ≫ p.b = t.b := sq.fac_right
    have bf : (j ≫ D.f) ≫ b = k ≫ E.f := by
      simpa only [i,top,coprod.inl_desc_assoc,coprod.inl_desc] using congrArg (fun m => (coprod.inl : K ⟶ K ⨿ K) ≫ m) sq.fac_left
    have bg : (j ≫ D.g) ≫ b = k ≫ E.g := by
      simpa only [i,top,coprod.inr_desc_assoc,coprod.inr_desc] using congrArg (fun m => (coprod.inr : K ⟶ K ⨿ K) ≫ m) sq.fac_left
    let a : D.A ⟶ E.A := BinaryCofan.IsColimit.desc H (b ≫ E.h) k
    have ha : D.h ≫ a = b ≫ E.h := BinaryCofan.IsColimit.inl_desc H _ _
    have ja : j ≫ a = k := BinaryCofan.IsColimit.inr_desc H _ _
    have extA {Y : C} {m n : D.A ⟶ Y} (x : D.h ≫ m = D.h ≫ n) (y : j ≫ m = j ≫ n) : m = n := BinaryCofan.IsColimit.hom_ext H x y
    refine ⟨{ a := a, b := b, cf := ?_, cg := ?_, ch := ha }, ?_, hb⟩
    · apply extA
      · simp only [← Category.assoc, D.hf, Category.id_comp, ha]
        simp [Category.assoc, E.hf]
      · simpa only [← Category.assoc, ja] using bf
    · apply extA
      · simp only [← Category.assoc, D.hg, Category.id_comp, ha]
        simp [Category.assoc, E.hg]
      · simpa only [← Category.assoc, ja] using bg
    · apply extA
      · rw [← Category.assoc, ha, Category.assoc, p.ch, ← Category.assoc, hb, t.ch]
      · rw [← Category.assoc, ja, hk]
  · intro T D cof hi E F p _ hp t
    obtain ⟨b, hb⟩ := cof p.b hp t.b
    have df : D.f = inv D.h := by rw [← cancel_epi D.h, D.hf, IsIso.hom_inv_id]
    have dg : D.g = inv D.h := by rw [← cancel_epi D.h, D.hg, IsIso.hom_inv_id]
    refine ⟨{ a := inv D.h ≫ b ≫ E.h, b := b, cf := ?_, cg := ?_, ch := ?_ }, ?_, hb⟩
    · simp [df, Category.assoc, E.hf]
    · simp [dg, Category.assoc, E.hg]
    · simp
    · rw [Category.assoc, Category.assoc, p.ch, ← Category.assoc b, hb, ← t.ch]
      simp
  · intro X n hi
    obtain ⟨x⟩ := n
    have hh : (Sum.inl x : X ⊕ X) = Sum.inr x := hi (show Sum.elim id id (Sum.inl x : X ⊕ X) = Sum.elim id id (Sum.inr x) from rfl)
    cases hh
