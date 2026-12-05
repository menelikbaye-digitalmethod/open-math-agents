import OMAStatements.S_mo_66353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66353.main := by
  intro A B P N _ _ _ _ _ hN baseChange picardVariety classMap descent exactness
  have : Module.Finite ℤ N := Module.Finite.iff_addGroup_fg.mpr hN
  have : Module.Finite ℤ P := Module.Finite.of_finite
  let g := classMap.toIntLinearMap.rangeRestrict
  have he : Function.Exact picardVariety.toIntLinearMap g := by
    intro b
    change g b = 0 ↔ b ∈ picardVariety.range
    rw [exactness]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hsurj : Function.Surjective g := by
    intro y
    rcases y.property with ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩
  have : Module.Finite ℤ B := Module.Finite.of_exact he hsurj
  exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective baseChange.toIntLinearMap descent)
