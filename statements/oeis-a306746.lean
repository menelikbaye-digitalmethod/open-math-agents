import Mathlib

/-!
# OEIS A306746: there is no Goldbug number of order 2

Source: https://oeis.org/A306746
A Goldbug number is an even number `2m` for which there is a set `P = {p1, ..., pk}` of prime
non-divisors of `2m` such that each prime factor of `(2m - p1) * (2m - p2) * ... * (2m - pk)` is in
`P` and `max(P)` is strictly between `m/2` and `m`. It is of order `k` if the maximal subset with
this property has size `k`. Terms (offset 1): 128, 1718, 1862, 1928, 6142. The entry (Craig J.
Beisel, Mar 07 2019; edited by Arthur O'Dwyer and Max Alekseyev, Feb 26 2026; name clarified by
Arthur O'Dwyer, Mar 06 2026) notes that A057896 shows there are no order-2 Goldbug numbers below
`10^24`, and claims that "theorem 3 from Scott [1993] implies that no additional order 2 Goldbugs
exist at all". The comment is unsigned. Since the entry calls this a consequence of Scott's
theorem, it is a claimed theorem rather than an open problem; it is stated here as the entry
states it.

Conventions. The even number `2m` is given by `m : ℕ`, and the claim is stated for every `m`. A
prime non-divisor of `2m` is a prime `p` with `¬ p ∣ 2m`. "Strictly between `m/2` and `m`" is
`m < 2 * max P` and `max P < m` for nonempty `P`. So every element of `P` is below `m`, the natural
subtraction `2m - p` is not truncated, and the product is positive. "Each prime factor of the
product is in `P`" is `Nat.primeFactors (∏ p ∈ P, (2m - p)) ⊆ P`. This is the wording of the name,
and the entry's PARI program tests the same inclusion. For fixed `m` these sets are closed under
binary union. If any exist, their union is the unique largest one. "Order `k`" therefore means that
some such set has `k` elements and none has more. The entry lists no order-2 Goldbug number, so "no
additional order 2 Goldbugs" is read as "no order 2 Goldbugs". Under these definitions, the
Goldbug numbers below 7200 are exactly 128, 1718, 1862, 1928, 6142, and 128 has order 14, as in
the entry's example. 2200 is not a Goldbug number: its largest closed set is `{3, 13}`, and
`13 < 550`, which matches the entry's other example.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a306746

/-- `P` is a Goldbug set for the even number `2 * m`: its elements are primes not dividing `2 * m`,
every prime factor of `∏ p ∈ P, (2 * m - p)` lies in `P`, and `max P` lies strictly between
`m / 2` and `m`. -/
def IsGoldbugSet (m : ℕ) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ ¬ p ∣ 2 * m) ∧
    (∏ p ∈ P, (2 * m - p)).primeFactors ⊆ P ∧
    ∃ h : P.Nonempty, m < 2 * P.max' h ∧ P.max' h < m

/-- `2 * m` is a Goldbug number of order `k`: some Goldbug set for `2 * m` has `k` elements and
none has more. -/
def IsGoldbugOfOrder (m k : ℕ) : Prop :=
  (∃ P : Finset ℕ, IsGoldbugSet m P ∧ P.card = k) ∧
    ∀ P : Finset ℕ, IsGoldbugSet m P → P.card ≤ k

theorem main : ∀ m : ℕ, ¬ IsGoldbugOfOrder m 2 := by
  sorry

end OMA.S_oeis_a306746
