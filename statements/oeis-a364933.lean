import Mathlib

/-!
# A364933: a(n) = Sum_{k=1..n} A191898(n,k)*[A191904(n,k) = A191898(n,k)].

Source: https://oeis.org/A364933
Credit: @Mapika (AI-assisted: Claude Code, model claude-opus-5-5).

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

## The conjecture

OEIS A364933, offset 1, FORMULA line (Mats Granvik, Aug 13 2023):

> Conjecture: a(n) = A057859(n) - A008472(n) - 1.

## Modelling choices

* `[ ]` is the Iverson bracket, so `a(n)` is the sum of `A191898(n,k)` over those
  `k = 1..n` with `A191904(n,k) = A191898(n,k)`.
* A191904 is given by its NAME: `T(n,k) = 1-k if k divides n, else 1`.
* A191898 is given by the closed form of its FORMULA line
  `T(n, k) = A023900(gcd(n,k))` (Mats Granvik, Jun 18 2012), where A023900(m) is
  `Product_{p prime, p | m} (1 - p)` (so A023900(1) = 1). The recursive definition in the NAME of
  A191898 is not re-derived here.
* A057859 (number of residue classes modulo n which contain a prime) is given by its FORMULA
  line `a(n) = A000010(n) + A001221(n)`, i.e. Euler's totient plus the number of distinct prime
  factors.
* A008472(n) is the sum of the distinct primes dividing n.
* These definitions reproduce the DATA line (`0, -1, -1, 0, -1, -2, -1, 2, 3, -2, ...`). All values
  are in `ℤ`; the identity is stated for every `n ≥ 1` (the offset), as the source gives no range.
-/

namespace OMA.S_oeis_a364933

/-- A023900: `Product_{p | m, p prime} (1 - p)`. -/
def A023900 (m : ℕ) : ℤ := ∏ p ∈ m.primeFactors, (1 - (p : ℤ))

/-- A191898 via its closed form `T(n,k) = A023900(gcd(n,k))`. -/
def A191898 (n k : ℕ) : ℤ := A023900 (Nat.gcd n k)

/-- A191904: `T(n,k) = 1 - k` if `k ∣ n`, else `1`. -/
def A191904 (n k : ℕ) : ℤ := if k ∣ n then 1 - (k : ℤ) else 1

/-- A364933. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, if A191904 n k = A191898 n k then A191898 n k else 0

/-- A057859 via `A000010(n) + A001221(n)`. -/
def A057859 (n : ℕ) : ℤ := (Nat.totient n : ℤ) + (n.primeFactors.card : ℤ)

/-- A008472: the sum of the distinct primes dividing `n`. -/
def A008472 (n : ℕ) : ℤ := ∑ p ∈ n.primeFactors, (p : ℤ)

/-- Granvik's conjecture (Aug 13 2023): `a(n) = A057859(n) - A008472(n) - 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = A057859 n - A008472 n - 1 := by
  sorry

end OMA.S_oeis_a364933
