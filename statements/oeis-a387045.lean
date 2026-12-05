import Mathlib

/-!
# OEIS A387045: no largest circle enclosing exactly k grid points

Source: https://oeis.org/A387045
Credit: @max-otc

Claim: the set of k such that, among circles enclosing exactly k integer lattice points strictly inside, there is no largest radius (only a least upper bound), is infinite.
Conventions: circles have arbitrary real center and positive real radius, and the points counted are those of ℤ×ℤ at distance strictly less than the radius. k ranges over all naturals, including 0, which does not affect infiniteness.
Not stated here: the list of terms and the offset 1 indexing, since the conjecture is only about infiniteness.
-/

namespace OMA.S_oeis_a387045

/-- The number of integer lattice points strictly inside the circle of center (x, y) and radius r. -/
noncomputable def cnt (x y r : ℝ) : ℕ :=
  Set.ncard {p : ℤ × ℤ | ((p.1 : ℝ) - x) ^ 2 + ((p.2 : ℝ) - y) ^ 2 < r ^ 2}

/-- The set of radii r > 0 of circles (any center) enclosing exactly k lattice points strictly inside. -/
def radii (k : ℕ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ∃ x y : ℝ, cnt x y r = k}

theorem main : {k : ℕ | ¬ ∃ r ∈ radii k, ∀ s ∈ radii k, s ≤ r}.Infinite := by
  sorry

end OMA.S_oeis_a387045
