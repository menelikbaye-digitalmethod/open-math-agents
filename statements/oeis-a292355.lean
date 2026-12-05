import Mathlib

/-!
# A292355: Rotational symmetry of equilateral polygons with prescribed angle increments.

Source: https://oeis.org/A292355
Credit: @Aryan-Poonacha

Normalize side length to one. On a counterclockwise convex boundary the edge
directions occur in circular order. After orienting one edge horizontally,
the allowed angles put all directions on the grid of 2n-th roots of unity.
Their multiplicities therefore specify the polygon up to translation. Repeated
directions retain the straight-angle corners permitted by A262181.

For a primitive 2n-th root z, the two directions i and i+n are opposites.
Thus closure is exactly vanishing of the signed direction polynomial at z,
equivalently divisibility by its minimal polynomial, the cyclotomic polynomial.
Noncollinearity excludes a flattened polygon. Conversely, sorting a noncollinear
closed multiset of unit vectors by direction traces a convex polygon. Rotating
changes the choice of horizontal direction by a cyclic shift; reflections are
not identified.
-/

namespace OMA.S_oeis_a292355

abbrev Counts := ℕ → ℕ

noncomputable def edgePolynomial (n : ℕ) (c : Counts) : Polynomial ℚ :=
  ∑ i ∈ Finset.range n, Polynomial.monomial i ((c i : ℚ) - c (i+n))

def Polygon (n : ℕ) (c : Counts) : Prop :=
  (∀ i, 2*n ≤ i → c i = 0) ∧ (∑ i ∈ Finset.range (2*n), c i) = n ∧
  (∃ i < n, ∃ j < n, i ≠ j ∧ 0 < c i + c (i+n) ∧ 0 < c j + c (j+n)) ∧
  Polynomial.cyclotomic (2*n) ℚ ∣ edgePolynomial n c

def shift (n t : ℕ) (c : Counts) : Counts :=
  fun i => if i < 2*n then c ((i+t) % (2*n)) else 0

def orbit (n : ℕ) (c : Counts) : Set Counts := {d | ∃ t < 2*n, d = shift n t c}

def symmetric (n : ℕ) (c : Counts) : Prop := ∃ t, 0 < t ∧ t < 2*n ∧ shift n t c = c

def polygons (n : ℕ) (p : Counts → Prop) : Set (Set Counts) :=
  {s | ∃ c, Polygon n c ∧ p c ∧ s = orbit n c}

theorem main : ∀ j : ℕ, 3 ≤ 2^j →
    (polygons (2^j) (symmetric (2^j))).ncard =
      (polygons (2^j) (fun _ => True)).ncard := by
  sorry

end OMA.S_oeis_a292355
