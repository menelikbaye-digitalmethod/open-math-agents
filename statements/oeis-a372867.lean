import Mathlib

/-!
# OEIS A372867: distinct smallest prime factors of composite 2^n + 1

Source: https://oeis.org/A372867
Credit: Sudharsan Rajendiran

A372867 lists the distinct terms of A242017 (the smallest prime factors of the composite numbers
of the form `2^n + 1`), in order of appearance: 3, 5, 17, 97, 641, 257, ... Bill McEachen
conjectured (Jun 12 2024) that every term except 3 belongs to A366609, the sequence of smallest
primes dividing `4^m + 1` (`m ≥ 0`). We state this conjecture.

Conventions: the terms of A372867 are exactly the values `Nat.minFac (2^n + 1)` for which
`2^n + 1` is composite, i.e. not prime (as `2^n + 1 ≥ 2`). Membership in A366609 means being
`Nat.minFac (4^m + 1)` for some `m`.
-/

namespace OMA.S_oeis_a372867

theorem main :
    ∀ n : ℕ, ¬ (2 ^ n + 1).Prime → (2 ^ n + 1).minFac ≠ 3 →
      ∃ m : ℕ, (4 ^ m + 1).minFac = (2 ^ n + 1).minFac := by
  sorry

end OMA.S_oeis_a372867
