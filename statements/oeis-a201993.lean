import Mathlib

/-!
# OEIS A201993: Cantrell's conjectured lower bound for packing unit circles in a circle

Source: https://oeis.org/A201993
Credit: Sudharsan Rajendiran

A201993(n) (offset 1) is the smallest `k` such that
`1 + (sqrt((4ρ - 1)^2 + 16ρ(k - 1)) - 1) / (4ρ) ≥ n`, where `ρ = π / (2 sqrt 3)`.
The bound was provided by David W. Cantrell (December 2008), and the entry states the conjecture
that it is possible to find packings such that A023393(n) ≥ a(n) for all n, where A023393(n) is
the maximal number of circles of radius 1 that can be packed in a circle of radius n.

Conventions: we state the conjecture directly as the existence, for every `n ≥ 1`, of a packing
of `a(n)` circles of radius 1 into a circle of radius `n` (which is equivalent to
A023393(n) ≥ a(n)). Circles have centres `c i` in the Euclidean plane; a unit circle lies in the
closed disc of radius `n` about the origin iff `‖c i‖ ≤ n - 1`, and two unit circles have disjoint
interiors iff their centres are at distance at least `2`. In the definition of `a`, `k - 1` is
computed in `ℝ`, and `Real.sqrt` of a negative number is `0` (only relevant for `k = 0`, which
never satisfies the inequality for `n ≥ 1`).
-/

namespace OMA.S_oeis_a201993

/-- The constant `ρ = π / (2 sqrt 3)` (the density of the hexagonal circle packing). -/
noncomputable def rho : ℝ := Real.pi / (2 * Real.sqrt 3)

/-- A201993(n): the smallest `k` with `1 + (sqrt((4ρ-1)^2 + 16ρ(k-1)) - 1) / (4ρ) ≥ n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | (n : ℝ) ≤
    1 + (Real.sqrt ((4 * rho - 1) ^ 2 + 16 * rho * ((k : ℝ) - 1)) - 1) / (4 * rho)}

/-- Cantrell's conjecture: for every `n ≥ 1`, `a(n)` circles of radius 1 can be packed into a
circle of radius `n`, i.e. A023393(n) ≥ a(n). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ c : Fin (a n) → EuclideanSpace ℝ (Fin 2),
        (∀ i, ‖c i‖ ≤ (n : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  sorry

end OMA.S_oeis_a201993
