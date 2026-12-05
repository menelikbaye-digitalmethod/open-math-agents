import OMAStatements.S_mo_86665
import Mathlib
open CategoryTheory OMA.S_mo_86665
 theorem OMA.solution : type_of% @OMA.S_mo_86665.main := by
  refine ⟨ZMod 2, ℤ, inferInstance, inferInstance, Int.castRingHom _, ZMod.intCast_surjective, ?_⟩
  intro C _ _ h F hf hG
  obtain ⟨G, -⟩ := hG
  obtain ⟨X⟩ := h
  have e : (𝟙 X + 𝟙 X : X ⟶ X) = 0 := by
    apply (hf X X).1
    simp only [map_add, F.unit, map_zero]
    decide
  have he := congrArg (G.map X X) e
  simp only [map_add, G.unit, map_zero] at he
  omega
