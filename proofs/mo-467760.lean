import OMAStatements.S_mo_467760
import Mathlib
open CategoryTheory Bicategory OMA.S_mo_467760
 theorem OMA.solution : type_of% @OMA.S_mo_467760.main := by
  intro B D _ _ F _ _ a b c i f l
  constructor
  · intro eta h k
    constructor
    · intro x y e
      apply (F.mapFunctor b c).map_injective
      apply (h (F.map k)).1
      simpa using congrArg (fun z => F.map₂ z ≫ (F.mapComp i k).hom) e
    · intro z
      obtain ⟨x,hx⟩ := (h (F.map k)).2 (F.map₂ z ≫ (F.mapComp i k).hom)
      obtain ⟨y,rfl⟩ := (F.mapFunctor b c).map_surjective x
      refine ⟨y,(F.mapFunctor a c).map_injective ?_⟩
      change F.map₂ (eta ≫ i ◁ y) = F.map₂ z
      simpa using congrArg (fun q => q ≫ (F.mapComp i k).inv) hx
  · intro eps h k
    constructor
    · intro x y e
      apply (F.mapFunctor b c).map_injective
      apply (h (F.map k)).1
      simpa using congrArg (fun z => (F.mapComp i k).inv ≫ F.map₂ z) e
    · intro z
      obtain ⟨x,hx⟩ := (h (F.map k)).2 ((F.mapComp i k).inv ≫ F.map₂ z)
      obtain ⟨y,rfl⟩ := (F.mapFunctor b c).map_surjective x
      refine ⟨y,(F.mapFunctor a c).map_injective ?_⟩
      change F.map₂ ((i ◁ y) ≫ eps) = F.map₂ z
      simpa using congrArg (fun q => (F.mapComp i k).hom ≫ q) hx
