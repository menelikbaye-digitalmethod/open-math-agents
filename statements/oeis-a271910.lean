import Mathlib

/-!
# OEIS A271910: isosceles triangles in an n X k grid

Source: https://oeis.org/A271910
Credit: Sudharsan Rajendiran

T(n,k) (n, k ≥ 1) is the number of ways to choose 3 distinct points from an n X k rectangular grid
so that they form an isosceles triangle of nonzero area. The entry states the conjecture that
for each n ≥ 2 there is a number K(n) such that row n satisfies the recurrence
a(k) = 2*a(k-1) - 2*a(k-3) + a(k-4) for k ≥ K(n). (Chai Wah Wu later reported a proof with an
explicit K(n); we state the original existence claim.)

Conventions: the grid is `{0..n-1} × {0..k-1}` in ℕ × ℕ; a choice of 3 points is a 3-element
Finset. It is an isosceles triangle iff it has a vertex a and the two other vertices b ≠ c
at equal squared distance from a, and the points are not collinear (nonzero cross product).
-/

namespace OMA.S_oeis_a271910

/-- Squared Euclidean distance of two grid points. -/
def dist2 (u v : ℕ × ℕ) : ℤ :=
  ((u.1 : ℤ) - v.1) ^ 2 + ((u.2 : ℤ) - v.2) ^ 2

/-- Twice the signed area of the triangle a b c. -/
def cross (a b c : ℕ × ℕ) : ℤ :=
  ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)

/-- The 3-point set S is a nondegenerate isosceles triangle. -/
abbrev IsIsosceles (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist2 a b = dist2 a c ∧ cross a b c ≠ 0

/-- T(n,k): the number of isosceles triangles with vertices in the n X k grid. -/
def T (n k : ℕ) : ℕ :=
  (((Finset.range n) ×ˢ (Finset.range k)).powersetCard 3 |>.filter IsIsosceles).card

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (T n k : ℤ) = 2 * T n (k - 1) - 2 * T n (k - 3) + T n (k - 4) := by
  sorry

end OMA.S_oeis_a271910
