import Mathlib

/-!
# Complete bipartite chromatic polynomials by counting palettes

Source: https://mathoverflow.net/questions/490433

A complete bipartite graph with left part of size m and right part of size n
has one edge between every vertex in the two parts. For each size k of the
palette used on the left, choose the palette, choose an onto left coloring,
then independently color the right vertices from the remaining q-k colors.
-/

open Finset

namespace OMA.S_mo_490433

abbrev Coloring (m n q : ℕ) :=
  {c : (Fin m → Fin q) × (Fin n → Fin q) // ∀ i j, c.1 i ≠ c.2 j}

noncomputable def surjectionCount (m k : ℕ) : ℕ := by
  classical
  exact Fintype.card { f : Fin m → Fin k // Function.Surjective f }

theorem main : ∀ m n q : ℕ,
    Fintype.card (Coloring m n q) =
      ∑ k ∈ range (q+1), q.choose k * surjectionCount m k * (q-k)^n := by
  sorry

end OMA.S_mo_490433

