import Mathlib

/-!
# A356856: Primes p such that the least positive primitive root of p (A001918) divides p-1.

Source: https://oeis.org/A356856
Credit: @chmillera-hub

The entry records that if the conjecture of Artin is true then this sequence is infinite,
because it contains all primes with primitive root 2. The statement below is that infinitude.

A positive integer `g` is a primitive root of a prime `p` when its residue class has
multiplicative order `p - 1` in `ZMod p`. The least positive primitive root of `2` is `1`.
The first terms are `2, 3, 5, 7, 11, 13, 19`, and `71` is a term because its least primitive
root is `7` and `7` divides `70`.
-/

namespace OMA.S_oeis_a356856

/-- There are infinitely many primes `p` such that the least positive primitive root of `p`
divides `p - 1`. -/
theorem main : {p : ℕ | p.Prime ∧ ∃ g : ℕ,
    IsLeast {h : ℕ | 0 < h ∧ orderOf (h : ZMod p) = p - 1} g ∧ g ∣ p - 1}.Infinite := by
  sorry

end OMA.S_oeis_a356856
