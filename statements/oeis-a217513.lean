import Mathlib

/-!
# OEIS A217513: asymptotics of the diamond-structure cluster sizes

Source: https://oeis.org/A217513
Credit: @max-otc

Claim: a(n) ~ Pi*(16*n)^(3/2)/48 as n tends to infinity.
Conventions: offset 0. a(n) is taken from the comment definition
a(n) = 2 * #{(x,y,z) in Z^3 : (4x+1)^2+(4y+1)^2+(4z+1)^2 <= 16n+3, x+y+z even}.
The search box |x|,|y|,|z| <= n+1 contains every solution, so the finite count is exact.
Not stated here: nothing; the whole conjecture is stated.
-/

namespace OMA.S_oeis_a217513

/-- a(n) = 2 * number of integer triples (x,y,z) with
(4x+1)^2+(4y+1)^2+(4z+1)^2 <= 16n+3 and x+y+z even. -/
noncomputable def a (n : ℕ) : ℕ :=
  2 * (((Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)) ×ˢ
        ((Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)) ×ˢ
          (Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)))).filter
    (fun p : ℤ × ℤ × ℤ =>
      (4 * p.1 + 1) ^ 2 + (4 * p.2.1 + 1) ^ 2 + (4 * p.2.2 + 1) ^ 2 ≤ 16 * (n : ℤ) + 3 ∧
        Even (p.1 + p.2.1 + p.2.2))).card

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => Real.pi * (16 * (n : ℝ)) ^ ((3 : ℝ) / 2) / 48) := by
  sorry

end OMA.S_oeis_a217513
