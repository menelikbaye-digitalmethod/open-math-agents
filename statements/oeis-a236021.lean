import Mathlib

/-!
# OEIS A236021: records in A236020, conjecturally a subsequence of A094348

Source: https://oeis.org/A236021
Credit: @max-otc

Claim: every term of A236021 is a term of A094348.
Conventions: A236020 lists the positive integers by increasing key log_tau(n) (sigma(n)), ties broken by size, with key 1 = 0 (Lean's log 1 = 0 and x/0 = 0). A positive n is a record in A236020 iff no larger m has a strictly smaller key, i.e. key n ≤ key m for all m > n.
A094348 is read as: n is the smallest positive integer divisible by at least j of the integers 1..k, for some 1 ≤ j ≤ k.
Not stated here: the terms are not enumerated, and the conjecture is not claimed for any other sequence.
-/

namespace OMA.S_oeis_a236021

/-- The key log_tau(n) (sigma(n)). -/
noncomputable def key (n : ℕ) : ℝ :=
  Real.log (ArithmeticFunction.sigma 1 n : ℕ) / Real.log (n.divisors.card : ℕ)

/-- n is a term of A236021: a record value of A236020. -/
def IsRecord (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, n < m → key n ≤ key m

/-- n is a term of A094348 (reading described in the module docstring). -/
def InA094348 (n : ℕ) : Prop :=
  ∃ j k : ℕ, 1 ≤ j ∧ j ≤ k ∧
    n = sInf {m : ℕ | 0 < m ∧ j ≤ ((Finset.Icc 1 k).filter (fun i => i ∣ m)).card}

theorem main : ∀ n : ℕ, IsRecord n → InA094348 n := by
  sorry

end OMA.S_oeis_a236021
