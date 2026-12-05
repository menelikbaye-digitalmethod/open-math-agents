import Mathlib

/-!
# OEIS A333512: Numbers nontrivially palindromic in exactly three consecutive number bases

Source: https://oeis.org/A333512
Credit: Sudharsan Rajendiran

A333512 lists the numbers `n` whose set of nontrivial palindromic bases (bases `b` with
`2 ≤ b ≤ n - 2` in which `n` is a palindrome) consists of exactly three consecutive integers
(1654123, 4564873, ...; e.g. 1654123 is a palindrome exactly in the bases 148, 149, 150). The entry
conjectures that the analogous sequence for `k ≥ 4` consecutive bases is empty, and states that every
term should be a prime number. We state both claims, as a conjunction.

Conventions: `n` is a palindrome in base `b` when its base-`b` digit list (`Nat.digits b n`) equals
its reverse. The set of nontrivial palindromic bases of `n` being exactly `k` consecutive bases is
`palBases n = Finset.Icc b (b + k - 1)` for some `b`.
-/

namespace OMA.S_oeis_a333512

/-- The nontrivial bases `2 ≤ b ≤ n - 2` in which `n` is a palindrome. -/
def palBases (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (n - 2)).filter fun b => (Nat.digits b n).reverse = Nat.digits b n

theorem main :
    (∀ n k b : ℕ, 4 ≤ k → palBases n ≠ Finset.Icc b (b + k - 1)) ∧
    (∀ n b : ℕ, palBases n = Finset.Icc b (b + 2) → n.Prime) := by
  sorry

end OMA.S_oeis_a333512
