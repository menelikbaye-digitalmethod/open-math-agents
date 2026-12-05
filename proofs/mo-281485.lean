import OMAStatements.S_mo_281485
import Mathlib
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits OMA.S_mo_281485
theorem OMA.solution : type_of% @OMA.S_mo_281485.main := by
  intro p hp
  let i := residue p
  have : IsClosedImmersion i := by
    apply IsClosedImmersion.spec_of_surjective
    intro x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(z : PadicInt p), map_intCast _ _⟩
  have : Mono i := inferInstance
  refine ⟨Over.map i, Iso.refl _, ?_⟩
  intro X
  change IsPullback (𝟙 X.left) X.hom (X.hom ≫ i) i
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) (by simp) ?_ ?_⟩⟩
  · intro s
    apply (cancel_mono i).mp
    simpa only [Category.assoc] using s.condition
  · intro s m h _
    simpa using h
