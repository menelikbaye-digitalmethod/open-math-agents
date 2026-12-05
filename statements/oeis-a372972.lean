import Mathlib

/-!
# A372972: Numbers k such that A372720(k) is negative

Source: https://oeis.org/A372972
Related: https://oeis.org/A372720, https://oeis.org/A361098, https://oeis.org/A008479,
https://oeis.org/A003557, https://oeis.org/A119288, https://oeis.org/A053669

Conjecture (from the entry): "Conjecture: proper subset of A361098, hence of A360765 and
A360768. This is to say that k = a(n) is such that A003557(k) >= A119288(k), i.e.,
k/rad(k) >= second smallest prime factor of k, and A003557(k) > A053669(k), where
A053669(k) is the smallest prime q that does not divide k."

Formalization notes.
* The entry says: let tau = A000005 and f = A008479, g = A372720; A372720(k) is
  tau(k) - A008479(k) (the entry: for prime powers p^m, A372720(p^m) = 1 since
  A008479(p^m) = m while tau = m+1). `g` is computed in the integers.
* A008479(k) is the number of m <= k with the same prime factors as k:
  `m.primeFactors = k.primeFactors`, counted over 1 <= m <= k.
* A372972 is the set of k >= 1 with `g k < 0`; `inA372972 k` is `0 < k ∧ g k < 0`.
* rad(k) = A007947(k) is the product of the distinct prime factors; A003557(k) = k/rad(k)
  (exact division, since rad k divides k).
* A119288(k) is the second smallest prime factor of k, or 1 if k is a prime power
  (or k = 1). For k not a prime power and k > 1 it is the least prime factor of k
  larger than the least prime factor `k.minFac`.
* A053669(k) is the smallest prime not dividing k.
* A361098, by the characterization stated in that entry: numbers k that are neither
  prime powers nor squarefree, such that rad(k) * A053669(k) < k and
  k/rad(k) >= A119288(k). (Mathlib's `IsPrimePow` excludes 1, but 1 is squarefree.)
* "Proper subset" is stated as: every term of A372972 lies in A361098, and some
  element of A361098 is not a term of A372972.
-/

namespace OMA.S_oeis_a372972

/-- A007947: squarefree kernel, the product of the distinct primes dividing k. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- A003557: k / rad(k). -/
def A003557 (k : ℕ) : ℕ := k / rad k

/-- A008479: number of m ≤ k with the same set of prime factors as k. -/
def A008479 (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun m => m.primeFactors = k.primeFactors)).card

/-- A372720: tau(k) - A008479(k). -/
def g (k : ℕ) : ℤ := (k.divisors.card : ℤ) - (A008479 k : ℤ)

/-- Membership in A372972 (offset 1). -/
def inA372972 (k : ℕ) : Prop := 0 < k ∧ g k < 0

/-- A119288: second smallest prime factor of k, or 1 if k is a prime power or k ≤ 1. -/
noncomputable def A119288 (k : ℕ) : ℕ :=
  if IsPrimePow k ∨ k ≤ 1 then 1 else sInf {p : ℕ | p.Prime ∧ p ∣ k ∧ k.minFac < p}

/-- A053669: smallest prime not dividing k. -/
noncomputable def A053669 (k : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ k}

/-- Membership in A361098. -/
def inA361098 (k : ℕ) : Prop :=
  ¬ IsPrimePow k ∧ ¬ Squarefree k ∧ rad k * A053669 k < k ∧ A119288 k ≤ A003557 k

theorem main :
    (∀ k : ℕ, inA372972 k → inA361098 k) ∧ (∃ k : ℕ, inA361098 k ∧ ¬ inA372972 k) := by
  sorry

end OMA.S_oeis_a372972
