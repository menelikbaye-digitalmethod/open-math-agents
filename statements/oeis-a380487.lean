import Mathlib

/-!
# OEIS A380487: divisibility conjecture

Source: https://oeis.org/A380487
Credit: @max-otc

Conjecture: there is a positive integer m with a(k) ∣ a(k+m) for all k ≥ 1.
Conventions: offset 1. The sequence lists the n ≥ 2 whose sum of distinct prime factors divides the product of distinct prime factors, and whose quotient is strictly greater than the quotient of every smaller such number. This record reading of 'each division yields a greater quotient' is my interpretation of the OEIS name; it matches the listed data checked by hand. a k is Nat.nth of that set at index k-1.
Not stated here: the 'smallest' part of the wording; only the existence of m is stated.
-/

namespace OMA.S_oeis_a380487

/-- Product of the distinct prime factors of n divided by their sum (natural division). -/
def q (n : ℕ) : ℕ := (∏ p ∈ n.primeFactors, p) / (∑ p ∈ n.primeFactors, p)

/-- n ≥ 2 and the sum of distinct prime factors divides their product. -/
def D (n : ℕ) : Prop := 2 ≤ n ∧ (∑ p ∈ n.primeFactors, p) ∣ (∏ p ∈ n.primeFactors, p)

/-- Membership: D n holds and the quotient is strictly larger than for every smaller D-number. -/
def S (n : ℕ) : Prop := D n ∧ ∀ m, m < n → D m → q m < q n

/-- The sequence with offset 1. -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth S (k - 1)

theorem main : ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + m) := by
  sorry

end OMA.S_oeis_a380487
