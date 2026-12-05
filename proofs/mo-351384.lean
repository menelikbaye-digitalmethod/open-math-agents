import OMAStatements.S_mo_351384
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_351384.main := by
  intro E F _ _ _ _ _ G _
  constructor
  · rintro ⟨L,A,h⟩ I hI
    exact A.map_injective I hI
  · intro h
    let L := G.leftAdjoint
    let A : L ⊣ G := Adjunction.ofIsRightAdjoint G
    refine ⟨L,A,⟨?_⟩⟩
    intro X Y f hf
    let m := Injective.ι (L.obj X)
    let n := Injective.factorThru (A.homEquiv _ _ m) f
    have he : L.map f ≫ (A.homEquiv _ _).symm n = m := by
      apply (A.homEquiv _ _).injective
      rw [A.homEquiv_naturality_left, Equiv.apply_symm_apply]
      exact Injective.comp_factorThru _ _
    exact mono_of_mono_fac he
