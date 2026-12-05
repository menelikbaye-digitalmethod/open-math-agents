import Mathlib

/-!
# OEIS A385409: smallest k with exactly n solutions of x^3+y^3+z^3+w^3 = k^2

Source: https://oeis.org/A385409
Credit: @max-otc

Claim: for every n ≥ 1 there is a positive integer k such that the equation
x^3 + y^3 + z^3 + w^3 = k^2 with 0 < x < y < z < w has exactly n integer solutions
(that is, a(n) exists for all n). Offset is 1, so n ranges over n ≥ 1.
Solutions are counted as quadruples (x,y,z,w); each is at most k since x^3 ≤ k^2, so
searching in Icc 1 k loses nothing.
-/

namespace OMA.S_oeis_a385409

/-- Number of quadruples 0 < x < y < z < w with x^3+y^3+z^3+w^3 = k^2. -/
def solCount (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k ×ˢ Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter
    (fun p : ℕ × ℕ × ℕ × ℕ =>
      p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
      p.1 ^ 3 + p.2.1 ^ 3 + p.2.2.1 ^ 3 + p.2.2.2 ^ 3 = k ^ 2)).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ solCount k = n := by
  sorry

end OMA.S_oeis_a385409
