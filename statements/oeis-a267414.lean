import Mathlib

/-!
# OEIS A267414: integers k such that k! is a sum of three nonnegative cubes

Source: https://oeis.org/A267414
Credit: Sudharsan Rajendiran

A267414 lists the integers `k ≥ 0` such that there exist nonnegative integers `x, y, z` with
`k! = x^3 + y^3 + z^3`; the data begin 0, 1, 2, 4, 9, 10, 11, 12, 14, 15, 16, ...
Altug Alkan, David A. Corneth and Chai Wah Wu (Aug 2020) conjectured (Conjecture II) that all
integers `k > 13` are terms (verified for `k < 34`). This also implies their Conjecture I
(natural density 1). We state Conjecture II.

Conventions: `x, y, z : ℕ` (nonnegative, zero allowed), `k !` is `Nat.factorial k`.
-/

namespace OMA.S_oeis_a267414

/-- `k` is a term of A267414: `k!` is a sum of three nonnegative cubes. -/
def IsTerm (k : ℕ) : Prop :=
  ∃ x y z : ℕ, k.factorial = x ^ 3 + y ^ 3 + z ^ 3

/-- Conjecture II of Alkan, Corneth and Wu: every integer `k > 13` is a term. -/
theorem main : ∀ k : ℕ, 13 < k → IsTerm k := by
  sorry

end OMA.S_oeis_a267414
