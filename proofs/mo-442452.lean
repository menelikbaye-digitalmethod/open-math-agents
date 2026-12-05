import OMAStatements.S_mo_442452
import Mathlib
open CategoryTheory OMA.S_mo_442452
theorem OMA.solution : type_of% @OMA.S_mo_442452.main := by
  intro C inst
  refine ⟨?_, ?_, ?_⟩
  · intro P Q
    have right (s : Square P Q) : P.b.inv ≫ s.val.1 ≫ Q.b.hom = s.val.2 := by
      rw [← s.property.2]; simp
    let f (s : Square P Q) : Inter P Q := ⟨s.val.1, by
      change (P.a.hom ≫ P.b.inv) ≫ s.val.1 = s.val.1 ≫ Q.a.hom ≫ Q.b.inv
      apply (cancel_mono Q.b.hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, right s, s.property.1]⟩
    let g (t : Inter P Q) : Square P Q := ⟨(t.val, P.b.inv ≫ t.val ≫ Q.b.hom), by
      constructor
      · have h := t.property
        change (P.a.hom ≫ P.b.inv) ≫ t.val = t.val ≫ Q.a.hom ≫ Q.b.inv at h
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using congrArg (fun k => k ≫ Q.b.hom) h
      · simp⟩
    refine ⟨⟨f,g,?_,?_⟩,fun _ => rfl⟩
    · intro s
      exact Subtype.ext (Prod.ext rfl (right s))
    · intro t; rfl
  · intro x u; ext; simp [loop, normal]
  · intro D i F P; ext; simp [loop, restrict]
