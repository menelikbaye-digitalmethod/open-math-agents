import Mathlib

namespace OMA.S_oeis_a290821

open scoped BigOperators
open Set

abbrev Point := Fin 2 → ℝ
abbrev Vertices := Fin 3 → Point

def IsEquilateral (side : ℕ) (p : Vertices) : Prop :=
  0 < side ∧ ∀ i j : Fin 3, i ≠ j →
    (∑ k : Fin 2, (p i k - p j k)^2) = (side : ℝ)^2

def triangle (p : Vertices) : Set Point := convexHull ℝ (range p)

/-- A primitive dissection into at most `n` tiles, with arbitrary
vertex coordinates and orientations. The tiles meet only on boundaries. -/
def HasPrimitiveDissection (n side : ℕ) : Prop :=
  ∃ (m : ℕ) (p : Vertices) (tiles : Fin m → Vertices) (sizes : Fin m → ℕ),
    0 < m ∧ m ≤ n ∧ IsEquilateral side p ∧
    (∀ i, IsEquilateral (sizes i) (tiles i)) ∧
    Finset.univ.gcd sizes = 1 ∧
    (⋃ i, triangle (tiles i)) = triangle p ∧
    ∀ i j, i ≠ j → Disjoint (interior (triangle (tiles i))) (interior (triangle (tiles j)))

/-- The Padovan numbers with the offset and initial values of A000931. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => padovan (n + 1) + padovan n

/-- The comparison with A000931 at index `k + 3`, as explicitly stated
in the conjecture. The existence of a dissection expresses the strict
lower bound without using a convention for an empty or unbounded supremum.
Sources: https://oeis.org/A290821 and https://oeis.org/A000931 -/
theorem main :
    ∀ k : ℕ, 20 < k → ∃ side : ℕ, padovan (k + 3) < side ∧
      HasPrimitiveDissection k side := by
  sorry

end OMA.S_oeis_a290821
