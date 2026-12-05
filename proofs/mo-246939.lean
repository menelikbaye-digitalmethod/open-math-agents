import OMAStatements.S_mo_246939
import Mathlib
open OMA.S_mo_246939
private theorem bij {X Y : Type} (f : X → Y) : Function.Bijective (fm f) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x y h
      exact congrArg Prod.fst (hi (show fm f (x,false) = fm f (y,false) by simp [fm,h]))
    · intro y
      obtain ⟨p,h⟩ := hs (y,false)
      exact ⟨p.1,congrArg Prod.fst h⟩
  · rintro ⟨hi,hs⟩
    constructor
    · intro p q h
      exact Prod.ext (hi (congrArg Prod.fst h)) (congrArg (fun z : F Y => z.2) h)
    · rintro ⟨y,b⟩
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨(x,b),rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_246939.main := by
  refine ⟨⟨fun X Y => ⟨fun k x b => k (x,b), fun k p => k p.1 p.2, fun _ => rfl, fun _ => rfl⟩, by intros; rfl, by intros; rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro X Y Z f g
    constructor
    · rintro ⟨⟨⟨x,y⟩,h⟩,b⟩ ⟨⟨⟨u,v⟩,k⟩,c⟩ e
      have ex : x = u := congrArg (fun t : Pull (fm f) (fm g) => t.val.1.1) e
      have ey : y = v := congrArg (fun t : Pull (fm f) (fm g) => t.val.2.1) e
      have eb : b = c := congrArg (fun t : Pull (fm f) (fm g) => t.val.1.2) e
      cases ex; cases ey; cases eb; rfl
    · rintro ⟨⟨⟨x,b⟩,y,c⟩,h⟩
      obtain ⟨h,rfl⟩ : f x = g y ∧ b = c := Prod.mk.inj h
      exact ⟨(⟨(x,y),congrArg Prod.fst h⟩,b),rfl⟩
  · intro X Y Z f g hf
    obtain ⟨hi,hs⟩ := (bij f).1 hf
    apply (bij _).2
    constructor
    · intro p q h
      exact Subtype.ext (Prod.ext (hi (p.property.trans ((congrArg g h).trans q.property.symm))) h)
    · intro y
      obtain ⟨x,h⟩ := hs (g y)
      exact ⟨⟨(x,y),h⟩,rfl⟩
  · intro h
    let f := fun _ : Bool => (PUnit.unit : PUnit)
    let p : PB f := ⟨(PUnit.unit, fun b => (b,b)), rfl⟩
    let q : PB f := ⟨(PUnit.unit, fun b => (false,b)), rfl⟩
    have e := h.1 (a₁ := (p,false)) (a₂ := (q,false)) rfl
    have u : true = false := congrArg (fun z : F (PB f) => (z.1.val.2 true).1) e
    contradiction
  · intro h
    let f := fun _ : Bool => (PUnit.unit : PUnit)
    let p : PB f := ⟨(PUnit.unit, fun b => (b,b)), rfl⟩
    obtain ⟨q,hq⟩ := h.2 (p,false)
    have a : q.1 = false := congrArg (fun z : F (PB f) => (z.1.val.2 false).1) hq
    have b : q.1 = true := congrArg (fun z : F (PB f) => (z.1.val.2 true).1) hq
    simp [a] at b
