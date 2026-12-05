import Mathlib

/-!
# OEIS A227849: a(n) = 2*floor(3/14*n^2) if n even, 2*round(3/14*n^2) - 1 if n odd.

Source: https://oeis.org/A227849

OEIS: "The degrees of the sequence of the G_2 polynomials defined by Bruce Westbury is conjectured
to be a(n)."

Westbury's polynomials are not formalized here. The theorem below is NOT that conjecture.
It is an auxiliary parity property of the formula.
-/

namespace OMA.S_oeis_a227849

def a (n : ℕ) : ℤ :=
  if n % 2 = 0 then 2 * (((3 * n ^ 2) / 14 : ℕ) : ℤ)
  else 2 * (((3 * n ^ 2 + 7) / 14 : ℕ) : ℤ) - 1

theorem main : ∀ n : ℕ, a n % 2 = (n : ℤ) % 2 := by
  sorry

end OMA.S_oeis_a227849
