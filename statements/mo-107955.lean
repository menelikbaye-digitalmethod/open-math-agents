import Mathlib

namespace OMA.S_mo_107955

def gain (k d : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (d+1), (min k j : ℕ)) / (d+1 : ℚ)

theorem main : ∀ n k : ℕ, ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
    ∃ (order : Fin n → ℕ) (back : Fin n → Finset (Fin n)),
      (∀ v, (back v).card ≤ k ∧
        ∀ u ∈ back v, G.Adj v u ∧ order u < order v) ∧
      ∑ v, gain k (G.degree v) ≤ ∑ v, ((back v).card : ℚ) := by
  sorry

end OMA.S_mo_107955
