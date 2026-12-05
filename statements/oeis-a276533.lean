import Mathlib

/-!
# OEIS A276533: Least prime p with A271518(p) = n (existence conjecture)

Source: https://oeis.org/A276533
Credit: @max-otc

Claim: for every positive integer n there is a prime p such that A271518(p) = n,
so that a(n) exists. A271518(m) is the number of ordered (w,x,y,z) in ℕ^4 with
w^2+x^2+y^2+z^2 = m and x+3y+5z a perfect square (0 counts as a square).
Conventions: n ≥ 1; zero is allowed for w, x, y, z.
-/

namespace OMA.S_oeis_a276533

/-- A271518(m): number of ordered nonnegative integer quadruples (w,x,y,z) with
w^2+x^2+y^2+z^2 = m and x+3y+5z a square. -/
def A271518 (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun t : ℕ × ℕ × ℕ × ℕ =>
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
      IsSquare (t.2.1 + 3 * t.2.2.1 + 5 * t.2.2.2))).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ A271518 p = n := by
  sorry

end OMA.S_oeis_a276533
