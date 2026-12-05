import Mathlib

/-!
# OEIS A340088: an infinitary analog of Lehmer's totient conjecture

Source: https://oeis.org/A340088
Credit: Sudharsan Rajendiran

A340088(n) = A091732(n) / gcd(n - 1, A091732(n)), where A091732 = iphi is the infinitary analog
of Euler's phi function. Antti Karttunen conjectures that a(n) = 1 iff `n = 1` or `n` is in
A050376 (the Fermi-Dirac primes `p^(2^k)`, `p` prime, `k ≥ 0`), an infinitary analog of Lehmer's
totient conjecture. (The entry's further remark about A302777 follows directly from this
conjecture and is not stated.)

Conventions: iphi is multiplicative with `iphi(p^e) = Π (p^(2^i) - 1)` over the positions `i` of
the 1-bits of the binary expansion of `e` (writing `p^e` as a product of distinct Fermi-Dirac
primes `p^(2^i)`); this reproduces the data of A091732. The bit positions of `e` are all below
`e + 1`, so the inner product over `range (e + 1)` is exact. Offset 1.
-/

namespace OMA.S_oeis_a340088

/-- A091732: the infinitary Euler phi function. -/
def iphi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, ∏ i ∈ Finset.range (n.factorization p + 1),
    if (n.factorization p).testBit i then p ^ (2 ^ i) - 1 else 1

/-- A340088(n) = iphi(n) / gcd(n - 1, iphi(n)). -/
def a (n : ℕ) : ℕ := iphi n / Nat.gcd (n - 1) (iphi n)

/-- A050376: `n` is a Fermi-Dirac prime `p^(2^k)`. -/
def IsFermiDiracPrime (n : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ n = p ^ (2 ^ k)

theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n = 1 ∨ IsFermiDiracPrime n) := by
  sorry

end OMA.S_oeis_a340088
