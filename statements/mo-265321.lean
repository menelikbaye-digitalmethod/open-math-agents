import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compact retracts containing a prescribed compact set

Source: E.G., MathOverflow question 265321,
https://mathoverflow.net/questions/265321.
Credit: @francescog91
-/

namespace OMA.S_mo_265321

theorem main :
    ∀ (n : ℕ) (U K : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U → Bornology.IsBounded U → IsCompact K → K ⊆ U →
      ∃ (L : Set (EuclideanSpace ℝ (Fin n))) (hLU : L ⊆ U),
        IsCompact L ∧ K ⊆ L ∧
        ∃ r : U → L, Continuous r ∧ ∀ x : L, r ⟨x, hLU x.property⟩ = x := by
  sorry

end OMA.S_mo_265321
