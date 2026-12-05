import Mathlib

namespace OMA.S_mo_317546

/-!
MathOverflow 317546, "Existence of a 'generic enough' lattice point interior to a lattice
triangle" (https://mathoverflow.net/questions/317546).

Let `T` be a lattice triangle in `ℝ²` (the convex hull of three non-collinear points of `ℤ²`)
with at least one interior lattice point. "Is it always possible to find a point
`p ∈ interior(T) ∩ ℤ²` satisfying `conv(p, v) ∩ ℤ² = {p, v}` for every vertex `v` of `T`?"

`main` states this for every lattice triangle. (The asker's later edit, after fedja's
counterexample `(0,0), (3,2), (1,3)`, asks the open-ended variant with "sufficiently many"
interior points, which is not formalised.)
-/

/-- the embedding `ℤ² → ℝ²` -/
def toR (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem main :
    ∀ a b c : ℤ × ℤ, ¬ Collinear ℝ ({toR a, toR b, toR c} : Set (ℝ × ℝ)) →
      (∃ p : ℤ × ℤ, toR p ∈ interior (convexHull ℝ {toR a, toR b, toR c})) →
      ∃ p : ℤ × ℤ, toR p ∈ interior (convexHull ℝ {toR a, toR b, toR c}) ∧
        ∀ v ∈ ({a, b, c} : Set (ℤ × ℤ)), ∀ q : ℤ × ℤ,
          toR q ∈ segment ℝ (toR p) (toR v) → q = p ∨ q = v := by
  sorry

end OMA.S_mo_317546
