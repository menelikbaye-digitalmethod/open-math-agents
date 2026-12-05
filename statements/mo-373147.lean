import Mathlib

/-!
# List total chromatic number of complete graphs

Source: https://mathoverflow.net/questions/373147
Credit: @zarnab222-dev

The question starts from: for an odd integer n, a complete graph on n vertices is list-edge-n choosable, and the
total chromatic number is n. This states the second fact: for every odd n, the total chromatic number of the
complete graph K_n is n. A total coloring of K_n (vertices Fin n) with k colors assigns colors in Fin k to vertices
and to edges (an edge color function on pairs, symmetric, used only for i != j) such that adjacent vertices, an edge
and each of its endpoints, and two edges sharing an endpoint get different colors. The total chromatic number is the
least such k, rendered as IsLeast.
-/

namespace OMA.S_mo_373147

/-- `K_n` has a total coloring with `k` colors. -/
def TotalColorable (n k : ℕ) : Prop :=
  ∃ (cv : Fin n → Fin k) (ce : Fin n → Fin n → Fin k),
    (∀ i j, ce i j = ce j i) ∧
    (∀ i j, i ≠ j → cv i ≠ cv j) ∧
    (∀ i j, i ≠ j → ce i j ≠ cv i) ∧
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → ce i j ≠ ce i l)

theorem main : ∀ n : ℕ, Odd n → IsLeast {k : ℕ | TotalColorable n k} n := by
  sorry

end OMA.S_mo_373147
