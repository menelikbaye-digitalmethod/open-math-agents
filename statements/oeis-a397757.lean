import Mathlib

/-!
# A397757: maximum length of a snake polyomino in a 6 X n rectangle

Source: https://oeis.org/A397757
Credit: @max-otc

Claim: a(n) = 2 + 15*n/4 + (n mod 4)/4 for n > 6, where a(n) is the maximum number of cells of a snake polyomino in a 6 X n rectangle.
Conventions: offset 1. A snake is a nonempty set of cells of the 6 X n grid graph whose induced subgraph is connected, has every cell with at most 2 neighbours in the set, and has some cell with at most 1 neighbour (so it is a path, not a cycle). The formula is stated over ℚ because of the divisions by 4.
-/

namespace OMA.S_oeis_a397757

/-- The 6 X n grid graph on cells `Fin 6 × Fin n`. -/
def grid (n : ℕ) : SimpleGraph (Fin 6 × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph 6) (SimpleGraph.pathGraph n)

/-- `S` is a snake polyomino: an induced path in the grid graph. -/
def IsSnake (n : ℕ) (S : Finset (Fin 6 × Fin n)) : Prop :=
  S.Nonempty ∧ ((grid n).induce (S : Set (Fin 6 × Fin n))).Connected ∧
  (∀ v ∈ S, {w | w ∈ S ∧ (grid n).Adj v w}.ncard ≤ 2) ∧
  (∃ v ∈ S, {w | w ∈ S ∧ (grid n).Adj v w}.ncard ≤ 1)

/-- Maximum size of a snake polyomino in a 6 X n rectangle. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (Fin 6 × Fin n), IsSnake n S ∧ S.card = k}

theorem main : ∀ n : ℕ, 6 < n →
    (a n : ℚ) = 2 + 15 * (n : ℚ) / 4 + ((n % 4 : ℕ) : ℚ) / 4 := by
  sorry

end OMA.S_oeis_a397757
