import Mathlib

/-!
# A077626: Largest term in periodic part of continued fraction expansion of square root of 1+3^n or 0 if 1+3^n is square.

Source: https://oeis.org/A077626

Comment of A077626 (Bernard Schott, Apr 25 2022):
  a(n) = 0 iff n = 1, as a consequence of Catalan's conjecture or Mihăilescu's theorem.
Offset 1 (data 0, 6, 10, 18, 30, 54, 92, ...).

Reading. If N = 1+3^n is not a perfect square, sqrt(N) is a quadratic irrational, so its
continued fraction is eventually periodic (Lagrange) and every term of the periodic part is a
positive integer; the largest such term is then at least 1 (in fact it is 2*floor(sqrt(N)), as the
entry's PARI program uses). If N is a square, a(n) = 0 by definition. Hence a(n) = 0 exactly when
1+3^n is a perfect square, and the comment says: for n >= 1, 1+3^n is a perfect square if and only
if n = 1. That equivalence is what is stated, in the same way as for the sibling entry A077625
(-1+2^n).
-/

namespace OMA.S_oeis_a077626

/-- For every n >= 1, 1+3^n is a perfect square (so that a(n) = 0) if and only if n = 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (IsSquare (1 + 3 ^ n) ↔ n = 1) := by
  sorry

end OMA.S_oeis_a077626
