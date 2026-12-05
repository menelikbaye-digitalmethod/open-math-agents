import Mathlib

/-!
# A224511: Roots of squares generated in A221643. That is, S = i^2 XOR (i+1)^2; increment i; if S
is a square then square root of S is appended to a(n). Initially i=0. XOR is the binary logical
exclusive-or operator.

Source: https://oeis.org/A224511
Credit: @Squee451

Data: 1, 5, 3, 9, 7, 13, 11, 21, 17, 15, 43, 45, 29, 19, 41, 25, 23, 59, 39, 27, 35, 33, 31, 85, ...

Conjecture (in the entry's comments; the entry is by Alex Ratushnyak, Apr 08 2013): this is a
permutation of odd numbers.

Conventions.
* The sequence lists, for i = 0, 1, 2, ..., the square root of `i^2 XOR (i+1)^2` whenever that
  number is a perfect square (`Nat.xor`, written `^^^`). Each `i` contributes at most one term.
* "A permutation of the odd numbers" is stated as two facts: every term is odd, and every odd
  positive integer `m` occurs exactly once, i.e. there is exactly one `i` with
  `i^2 XOR (i+1)^2 = m^2`.
-/

namespace OMA.S_oeis_a224511

theorem main :
    (∀ i r : ℕ, i ^ 2 ^^^ (i + 1) ^ 2 = r ^ 2 → Odd r) ∧
    (∀ m : ℕ, Odd m → ∃! i : ℕ, i ^ 2 ^^^ (i + 1) ^ 2 = m ^ 2) := by
  sorry

end OMA.S_oeis_a224511
