import Mathlib

/-!
# Odd Steinhaus problem for finite sets

Question by domotorp (Dömötör Pálvölgyi):
https://mathoverflow.net/questions/377307
Also posed in https://coge.elte.hu/WERT/palvolgyi.pdf.
Formalization by ANaka.

Congruent copies are images under arbitrary Euclidean isometries, including
reflections. The set A is arbitrary; no measurability is assumed. The
intersection counted below is finite because S is finite.
-/

namespace OMA.S_mo_377307

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Does an even finite set admit a set meeting each congruent copy oddly? -/
theorem main :
    ∃ S : Finset Plane, Even S.card ∧
      ∃ A : Set Plane, ∀ e : Plane ≃ᵢ Plane,
        Odd (A ∩ e '' (S : Set Plane)).ncard := by
  sorry

end OMA.S_mo_377307
