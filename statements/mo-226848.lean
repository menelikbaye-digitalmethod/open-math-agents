import Mathlib

/-!
# Nontrivial conditions under which x + y + z divides 1 - xyz

Source: https://mathoverflow.net/questions/226848

The question: for any nonzero integers $(x, y, z)$ such that $x + y + z$ divides $1 - xyz$, it
is easy to verify that $\gcd(x + y, z) = 1$. But what are the nontrivial conditions such that
the divisibility holds?

The open-ended part (a full characterization of the solutions) is not a precise statement, so
`main` formalizes the two precise claims made on the page:

1. the claim of the question: for nonzero integers `x, y, z` with `x + y + z ∣ 1 - x * y * z`
   one has `gcd (x + y, z) = 1`;
2. the claim of the (only) answer: for all integers `y, z`, the value
   `X = y ^ 2 * z + y * z ^ 2 - y - z + 1` gives a solution, i.e. `X + y + z ∣ 1 - X * y * z`
   (the answer notes the quotient is `1 - y * z`).

A disproof would exhibit either nonzero `x, y, z` with the divisibility but
`gcd (x + y, z) ≠ 1`, or integers `y, z` for which `X` is not a solution.

Formalization notes:
* Integers are `ℤ` and divisibility is `Int` divisibility `∣`. In Lean `0 ∣ a` means `a = 0`,
  which is the usual convention for divisibility of integers, so the case `x + y + z = 0` is
  covered with its standard meaning.
* `gcd (x + y, z)` is `Int.gcd (x + y) z`, a natural number; `= 1` says they are coprime.
* The answer's family is stated for all integers `y, z` as written in the answer: the identity
  `1 - X * y * z = (X + y + z) * (1 - y * z)` holds as polynomials, so no exceptional set is
  needed for the divisibility itself (when `X + y + z = 0` it reads `0 ∣ 0`).
-/

namespace OMA.S_mo_226848

theorem main :
    (∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y + z ∣ 1 - x * y * z →
      Int.gcd (x + y) z = 1) ∧
    (∀ y z : ℤ, (y ^ 2 * z + y * z ^ 2 - y - z + 1) + y + z ∣
      1 - (y ^ 2 * z + y * z ^ 2 - y - z + 1) * y * z) := by
  sorry

end OMA.S_mo_226848
