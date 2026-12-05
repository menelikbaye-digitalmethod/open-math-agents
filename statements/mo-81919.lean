import Mathlib

/-!
# Can you randomly sample graphs with quadratic growth?

Source: https://mathoverflow.net/questions/81919
Credit: @bry789123-star

The post lets `𝒢` be the set of all infinite connected graphs in which, for
every vertex and every `n ≥ 1`, there are exactly `4n` vertices at distance
exactly `n` from it, and says that, as an example, the infinite square grid
is an element of `𝒢`. This is stated here for the grid on `ℤ × ℤ` (two points
are adjacent when they differ by one unit step in one coordinate): it is
connected and has exactly `4n` vertices at distance `n` from every vertex.
The post's question (how to sample balls of such graphs at random) is not
what is stated.
-/

namespace OMA.S_mo_81919

/-- The infinite square grid on `ℤ × ℤ`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun u v => (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

theorem main : grid.Connected ∧
    ∀ (v : ℤ × ℤ) (n : ℕ), 1 ≤ n → {w : ℤ × ℤ | grid.dist v w = n}.ncard = 4 * n := by
  sorry

end OMA.S_mo_81919
