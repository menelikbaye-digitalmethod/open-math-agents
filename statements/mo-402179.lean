import Mathlib

/-!
# Simultaneous Galois closure for the two cubic maps

Source: https://mathoverflow.net/questions/402179
Credit: @parton69

The source explicitly asks whether its two named subfields of ℂ(x) admit a
simultaneous finite Galois closure. This states the negative answer to that
question. The individual extensions are separable of degree three. The two
subfields generate ℂ(x), so the example also answers the existence question
in the compositum case in the negative.
-/

namespace OMA.S_mo_402179

open Polynomial

abbrev L := RatFunc ℂ

noncomputable def f : Polynomial ℂ := X * (X - 1) ^ 2
noncomputable def g : Polynomial ℂ := X ^ 2 * (X - 1)

noncomputable abbrev K (p : Polynomial ℂ) : IntermediateField ℂ L :=
  IntermediateField.adjoin ℂ {algebraMap (Polynomial ℂ) L p}

theorem main :
    Module.finrank (K f) L = 3 ∧ Module.finrank (K g) L = 3 ∧
    Algebra.IsSeparable (K f) L ∧ Algebra.IsSeparable (K g) L ∧
    K f ⊔ K g = ⊤ ∧
    ∀ (E : Type*) [Field E] [Algebra L E] [FiniteDimensional L E],
      ¬ (IsGalois (K f) E ∧ IsGalois (K g) E) := by
  sorry

end OMA.S_mo_402179
