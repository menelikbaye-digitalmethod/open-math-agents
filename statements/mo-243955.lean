import Mathlib

/-!
# Induced matchings in a bipartite graph with every matching having the same number of edges

Source: https://mathoverflow.net/questions/243955
Credit: @marcusbuffett
-/

namespace OMA.S_mo_243955

open scoped BigOperators

/-- An edge partition into induced matchings of size at least three cannot
attain the degree bound when the matchings are smaller than the side of
the bipartition. Here (a_i,b_i) are the two endpoint lists of matching i. -/
theorem main : ∀ (n k m : ℕ), 3 ≤ k → k < n → k ∣ n →
    ∀ (E : Fin n → Fin n → Prop) (a b : Fin m → Fin k ↪ Fin n),
      Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)) →
      (∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y)) →
      (∀ i j l, E (a i j) (b i l) ↔ j = l) →
      m * k < n * (n + 1 - k) := by
  sorry

end OMA.S_mo_243955
