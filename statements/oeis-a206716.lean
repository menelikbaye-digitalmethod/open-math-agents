/-
OEIS A206716:
(1/5)A206715, where A206715 is the sequence of positive integers matched to
{0,1}-polynomials divisible by x^2 + 1 (i.e. p(n, i) = 0, enumerated via binary
expansions as in A206074).
Offset: 1,2
Data: 1,2,3,4,6,8,9,12,13,15,16,17,18,19,21,24,25,26,27,30,32,33,34,35,36,38,39,...

Conjecture (OEIS A206716, Comments):
It is conjectured that all the terms of this sequence are integers; this may be
equivalent to the conjecture at A131853.
-/
import Mathlib

namespace OMA.S_oeis_a206716

/-- The {0,1}-polynomial `p(n, x)` associated to `n` via its binary expansion (`A206074`). -/
noncomputable def binPoly (n : ℕ) : Polynomial ℤ :=
  (Nat.digits 2 n).foldr (fun (d : ℕ) p => Polynomial.C (d : ℤ) + Polynomial.X * p) 0

/-- Membership in `A206715`: `n >= 1` and `p(n, i) = 0` (equivalently `x^2 + 1` divides `p(n, x)`). -/
def IsA206715 (n : ℕ) : Prop :=
  1 ≤ n ∧ Polynomial.aeval Complex.I (binPoly n) = 0

/-- Every term of `A206716 = (1/5) * A206715` is an integer, i.e., `n / 5 ∈ ℤ` for all `n` in `A206715`. -/
theorem main :
    ∀ n : ℕ, IsA206715 n → ∃ m : ℤ, (n : ℚ) / 5 = (m : ℚ) := by
  sorry

end OMA.S_oeis_a206716
