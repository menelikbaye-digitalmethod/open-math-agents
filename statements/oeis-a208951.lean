import Mathlib

/-!
# OEIS A208951: twice the maximal convex hull area of a permutation's point set

Source: https://oeis.org/A208951
Credit: @max-otc

Claim: a(n) is twice the maximum, over permutations p of {1..n}, of the area of the convex hull
of the points (i, p(i)), i = 1..n. Conjecture (Peter Kagey): a(n) = 2n^2 - 8n + 10 for n >= 4.
Conventions: offset 1; the area is the Lebesgue measure of the convex hull in ℝ × ℝ, taken as a real number.
The maximum is a sSup over the finite set of permutations, and a is real-valued.
-/

namespace OMA.S_oeis_a208951

/-- Area of the convex hull of the points (i, p(i)), for i = 1..n, in the plane. -/
noncomputable def hullArea (n : ℕ) (p : Equiv.Perm (Fin n)) : ℝ :=
  (MeasureTheory.volume
    (convexHull ℝ (Set.range fun i : Fin n =>
      ((((i : ℕ) : ℝ) + 1, (((p i : Fin n) : ℕ) : ℝ) + 1) : ℝ × ℝ)))).toReal

/-- Twice the maximum hull area over all permutations of Fin n. -/
noncomputable def a (n : ℕ) : ℝ :=
  2 * sSup (Set.range fun p : Equiv.Perm (Fin n) => hullArea n p)

theorem main : ∀ n : ℕ, 4 ≤ n → a n = 2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 10 := by
  sorry

end OMA.S_oeis_a208951
