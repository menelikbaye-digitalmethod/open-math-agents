import Mathlib

/-!
# Uniqueness of the pair (16, 28) in A399369

Source: https://oeis.org/A399369
Conjecture: Conjecture 2 of the entry

A399369 lists the numbers k such that p^p divides k for some prime p and there is j < k with
A376418(j) = A376418(k). Conjecture 2 of the entry: k = 28, j = 16 is the only such pair with
A376418(k) = A376418(j) and A003415(k) = A003415(j).

Here A003415 is the arithmetic derivative, A276085 is the primorial base logarithm (completely
additive, with A276085(p) the product of the primes below p), A276086 is the primorial base
exponential (the primorial base digits of n become the exponents of 2, 3, 5, 7, ...), and
A376418(n) = n - A276086(A276085(n)). The pairs are taken with 0 < j < k. The definitions follow
the Apache-2.0 formalization at github.com/257-1807/oeis-a399369 (`PrimeCarry`), with the next
prime written as a least element and the digit loop given a fuel argument.
-/

namespace OMA.S_oeis_a399369

/-- The product of all primes below `p`, the primorial weight of the digit of prime `p`. -/
def weight : ℕ → ℕ
  | 0 => 1
  | p + 1 => weight p * (if p.Prime then p else 1)

/-- A276085: the primorial base logarithm, adding `weight p` for every prime factor `p` of `n`,
with multiplicity. -/
def primorialLog (n : ℕ) : ℕ := (n.primeFactorsList.map weight).sum

/-- The least prime larger than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- Read primorial base digits of `code` from the right, the radices being `p` and the primes
after it, and use them as exponents. `fuel` bounds the number of digits read. -/
noncomputable def decodeF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, p, code =>
    if code = 0 then 1 else p ^ (code % p) * decodeF fuel (nextPrime p) (code / p)

/-- A276086: the primorial base exponential. `code` digits are always enough. -/
noncomputable def primorialExp (code : ℕ) : ℕ := decodeF code 2 code

/-- A376418: `n - A276086(A276085(n))`. -/
noncomputable def gap (n : ℕ) : ℕ := n - primorialExp (primorialLog n)

/-- A003415: the arithmetic derivative; each prime factor `p` of `n` (with multiplicity)
contributes `n / p`. -/
def derivative (n : ℕ) : ℕ := (n.primeFactorsList.map fun p => n / p).sum

/-- **Conjecture 2 of A399369**: if `0 < j < k`, `p^p ∣ k` for some prime `p`,
`A376418(j) = A376418(k)` and `A003415(j) = A003415(k)`, then `(j, k) = (16, 28)`. -/
theorem main :
    ∀ j k : ℕ, 0 < j → j < k → (∃ p : ℕ, p.Prime ∧ p ^ p ∣ k) → gap j = gap k →
      derivative j = derivative k → j = 16 ∧ k = 28 := by
  sorry

end OMA.S_oeis_a399369
