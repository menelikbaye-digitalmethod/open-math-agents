import Mathlib

/-!
# OEIS A379753: numbers that set records in A379752

Source: https://oeis.org/A379753
Credit: Sudharsan Rajendiran

A379752 gives, for `k` in A375055 (nonsquarefree numbers divisible by at least 3 distinct primes),
the number of pairs `(d, k/d)` with `d ∣ k`, `d < k/d`, `gcd(d, k/d) > 1`, and neither
`rad(d) ∣ k/d` nor `rad(k/d) ∣ d`. A379753 lists the numbers `k` (in A375055) that set records
in A379752. The entry conjectures that A379753 is a subset of A332785 = A126706 \ A286708, where
A126706 is the positive integers that are neither squarefree nor prime powers, and A286708 is the
powerful numbers (A001694) that are not prime powers.

Conventions: `k` sets a record when `k` is in A375055 and its count is strictly larger than the
count of every smaller element of A375055 (so the first element, 60, is a record).
`rad(d) ∣ m` is expressed as: every prime factor of `d` divides `m`. A number `k ≥ 1` is powerful
when `p^2 ∣ k` for every prime `p ∣ k`.
-/

namespace OMA.S_oeis_a379753

/-- Membership in A375055: nonsquarefree numbers with at least 3 distinct prime factors. -/
def InA375055 (k : ℕ) : Prop := ¬ Squarefree k ∧ 3 ≤ k.primeFactors.card

/-- A379752 as a function of `k`: the number of pairs `(d, k/d)` with `d < k/d`,
`gcd(d, k/d) > 1`, `rad(d) ∤ k/d` and `rad(k/d) ∤ d`. -/
def cnt (k : ℕ) : ℕ :=
  (k.divisors.filter fun d =>
    d < k / d ∧ 1 < Nat.gcd d (k / d) ∧ ¬ (∀ p ∈ d.primeFactors, p ∣ k / d) ∧
      ¬ (∀ p ∈ (k / d).primeFactors, p ∣ d)).card

/-- `k` sets a record in A379752 (i.e. `k` is a term of A379753). -/
def IsRecord (k : ℕ) : Prop := InA375055 k ∧ ∀ j < k, InA375055 j → cnt j < cnt k

/-- Powerful numbers (A001694): every prime factor occurs at least squared. -/
def Powerful (k : ℕ) : Prop := 1 ≤ k ∧ ∀ p ∈ k.primeFactors, p ^ 2 ∣ k

/-- Membership in A126706: positive integers neither squarefree nor prime powers. -/
def InA126706 (k : ℕ) : Prop := 1 ≤ k ∧ ¬ Squarefree k ∧ ¬ IsPrimePow k

/-- Membership in A286708: powerful numbers that are not prime powers. -/
def InA286708 (k : ℕ) : Prop := Powerful k ∧ ¬ IsPrimePow k

/-- Conjecture: every term of A379753 lies in A332785 = A126706 \ A286708. -/
theorem main : ∀ k : ℕ, IsRecord k → InA126706 k ∧ ¬ InA286708 k := by
  sorry

end OMA.S_oeis_a379753
