import Mathlib

/-!
# A241947: no square greater than 4, and finiteness

Source: https://oeis.org/A241947
Credit: @prbuckley

A241947 lists those n for which A241927(n)=2, i.e., for which no square k²≥1
makes n-k² a Fermi-Dirac semiprime (a product of two distinct terms of
A050376, the numbers p^(2^k) with p prime), with the additional requirement
that those two factors have the same parity when n itself is a square.

A comment of Shevelev records that if this sequence contains no perfect
square greater than 4, then the Goldbach conjecture in Fermi-Dirac arithmetic
(every even integer ≥4 is a sum of two A050376 terms) is true, and that by
analogy with A100570 the sequence is also supposed to be finite. We formalize
those two claims about the sequence.
-/

namespace OMA.S_oeis_a241947

/-- Fermi-Dirac primes: numbers of the form `p^(2^k)` with `p` prime. -/
def IsFermiDiracPrime (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ n = p ^ (2 ^ k)

/-- `n` is a term of A241947. -/
def IsA241947 (n : ℕ) : Prop :=
  ¬ ∃ k p q : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧
      IsFermiDiracPrime p ∧ IsFermiDiracPrime q ∧ p ≠ q ∧
      (IsSquare n → p % 2 = q % 2) ∧
      n - k ^ 2 = p * q

/-- No perfect square greater than 4 appears in the sequence, and the
sequence is finite. -/
theorem main :
    (∀ m : ℕ, 3 ≤ m → ¬ IsA241947 (m ^ 2)) ∧
    (∃ N : ℕ, ∀ n : ℕ, N < n → ¬ IsA241947 n) := by
  sorry

end OMA.S_oeis_a241947
