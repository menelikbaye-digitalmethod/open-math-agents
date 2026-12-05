import Mathlib

/-!
# OEIS A288249: conjectured closed form for large n

Source: https://oeis.org/A288249
Credit: @max-otc

a(n) is twice the largest area of a simple n-gon whose vertices (x i, y i), i = 0..n-1 (taken in cyclic order), have x and y each a permutation of 1..n, with no two edges parallel.
The claim is the conjecture a(n) = 2*n^2 - 9*(n-1) for all n > 22.
Conventions: offset 3. Edge i joins vertex i to vertex (i+1) % n. The polygon is simple iff non-adjacent edges (closed segments) do not meet. Adjacent edges are non-parallel, so they meet only at their shared vertex. For non-parallel segments, closed segments meet iff d1*d2 ≤ 0 and d3*d4 ≤ 0 for the orientation values. The twice-area is the absolute value of the shoelace sum.
-/

namespace OMA.S_oeis_a288249

/-- 2D cross product of (a,b) and (c,d). -/
def cr (a b c d : ℤ) : ℤ := a * d - b * c

/-- Validity of vertex coordinate sequences x, y (as ℕ → ℕ, indices below n) for an n-gon. -/
def Valid (n : ℕ) (x y : ℕ → ℕ) : Prop :=
  Set.BijOn x (Set.Iio n) (Set.Icc 1 n) ∧ Set.BijOn y (Set.Iio n) (Set.Icc 1 n) ∧
  (∀ i < n, ∀ j < n, i ≠ j →
    cr ((x ((i+1) % n) : ℤ) - x i) ((y ((i+1) % n) : ℤ) - y i)
       ((x ((j+1) % n) : ℤ) - x j) ((y ((j+1) % n) : ℤ) - y j) ≠ 0) ∧
  (∀ i < n, ∀ j < n, i ≠ j → (i+1) % n ≠ j → (j+1) % n ≠ i →
    ¬ ( cr ((x ((i+1) % n) : ℤ) - x i) ((y ((i+1) % n) : ℤ) - y i)
          ((x j : ℤ) - x i) ((y j : ℤ) - y i)
        * cr ((x ((i+1) % n) : ℤ) - x i) ((y ((i+1) % n) : ℤ) - y i)
          ((x ((j+1) % n) : ℤ) - x i) ((y ((j+1) % n) : ℤ) - y i) ≤ 0 ∧
        cr ((x ((j+1) % n) : ℤ) - x j) ((y ((j+1) % n) : ℤ) - y j)
          ((x i : ℤ) - x j) ((y i : ℤ) - y j)
        * cr ((x ((j+1) % n) : ℤ) - x j) ((y ((j+1) % n) : ℤ) - y j)
          ((x ((i+1) % n) : ℤ) - x j) ((y ((i+1) % n) : ℤ) - y j) ≤ 0 ))

/-- Twice the area by the shoelace formula. -/
def area2 (n : ℕ) (x y : ℕ → ℕ) : ℕ :=
  (∑ i ∈ Finset.range n,
    ((x i : ℤ) * y ((i+1) % n) - (x ((i+1) % n) : ℤ) * y i)).natAbs

/-- The sequence: maximum of twice the area over valid polygons. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {v : ℕ | ∃ x y : ℕ → ℕ, Valid n x y ∧ v = area2 n x y}

theorem main : ∀ n : ℕ, 22 < n → (a n : ℤ) = 2 * (n : ℤ)^2 - 9 * ((n : ℤ) - 1) := by
  sorry

end OMA.S_oeis_a288249
