import Mathlib

/-!
# OEIS A398490

Source: https://oeis.org/A398490
Credit: @saques

A398490: `a(n)` is the maximum number of sides of a simple polygon with positive integer side
lengths inscribed in a circle of radius `n`. Data: 6, 6, 6, 6, 6, 6, 6, 10, 6, 6, …

Conjecture: `a(n)` is even for every `n`.

## Formalization notes

* A simple polygon whose vertices all lie on a circle is convex and visits its vertices in their
  circular order. Going around the circle, consecutive vertices cut it into `k` arcs with central
  angles `θ_i > 0` summing to `2π`, and the side joining them is the chord of length
  `2 n sin(θ_i / 2)`. Conversely any such angles give an inscribed simple `k`-gon (for `k ≥ 3`).
  So a `k`-gon with positive integer sides `l_i` inscribed in the circle of radius `n` exists iff
  there are `θ_i > 0` with `∑ θ_i = 2π` and `l_i = 2 n sin(θ_i / 2)`.
* A polygon has at least `3` sides. The OEIS offset is `1`, so `n ≥ 1`.
* Each side is at least `1`, so each `θ_i` is bounded below and the set of admissible `k` is
  finite; it contains `6` (the regular hexagon of side `n`). Hence `a(n)` is its supremum,
  written `sSup`.
-/

namespace OMA.S_oeis_a398490

/-- There is a simple `k`-gon with positive integer sides inscribed in a circle of radius `n`. -/
def Inscribable (n k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ (l : Fin k → ℕ) (θ : Fin k → ℝ),
    (∀ i, 0 < l i) ∧ (∀ i, 0 < θ i) ∧ ∑ i, θ i = 2 * Real.pi ∧
    ∀ i, (l i : ℝ) = 2 * n * Real.sin (θ i / 2)

/-- `a(n)`: the maximum number of sides of such a polygon. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Inscribable n k}

/-- Conjecture: `a(n)` is even for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Even (a n) := by
  sorry

end OMA.S_oeis_a398490
