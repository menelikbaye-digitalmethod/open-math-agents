import Mathlib

/-!
# Maximum induced trees in rectangular grid graphs

Source: https://oeis.org/A398270
Conjecture: Andrew Howroyd

The retained vertices of any feedback vertex set induce a forest.
The conjectured equality says a largest induced forest can be chosen
to be a tree.
-/

namespace OMA.S_oeis_a398270

open SimpleGraph

def grid (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (pathGraph m).boxProd (pathGraph n)

theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    ∃ t : Finset (Fin m × Fin n), ((grid m n).induce (↑t : Set (Fin m × Fin n))).IsTree ∧
      ∀ u : Finset (Fin m × Fin n),
        ((grid m n).induce (↑u : Set (Fin m × Fin n))).IsAcyclic → u.card ≤ t.card := by
  sorry

end OMA.S_oeis_a398270
