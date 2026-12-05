import Mathlib

/-!
# Properties of the "girth function" of a matroid

Source: https://mathoverflow.net/questions/445542
Credit: @marcusbuffett
-/

namespace OMA.S_mo_445542

open scoped BigOperators

/-- The size of the smallest dependent subset, with infinity for an
independent set. -/
noncomputable def inducedGirth {E : Type*} (M : Matroid E) (S : Finset E) : ℕ∞ :=
  ⨅ D : {D : Finset E // D ⊆ S ∧ ¬ M.Indep (D : Set E)}, (D.val.card : ℕ∞)

/-- The girth function is antitone, but it is neither submodular nor
supermodular even on the full ground set of a finite matroid. -/
theorem main :
    (∀ (E : Type) (M : Matroid E), Antitone (inducedGirth M)) ∧
    (∃ (M : Matroid (Fin 3 ⊕ Fin 2)) (_ : M.E = Set.univ)
      (A B C D : Finset (Fin 3 ⊕ Fin 2)),
      inducedGirth M A + inducedGirth M B <
        inducedGirth M (A ∪ B) + inducedGirth M (A ∩ B) ∧
      inducedGirth M (C ∪ D) + inducedGirth M (C ∩ D) <
        inducedGirth M C + inducedGirth M D) := by
  sorry

end OMA.S_mo_445542
