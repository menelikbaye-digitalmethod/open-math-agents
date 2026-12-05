import Mathlib

/-!
# OEIS A306978: numbers with record number of iterations of x -> A306938(x) to reach 1

Source: https://oeis.org/A306978
Credit: @max-otc

Claim (Daniel Suteu's conjecture): for the sequence a (offset 1) of record-setters of A306944,
sqrt(3) < a(n)/a(n-1) <= 3 for all n >= 2.
Conventions: A306938(x) = x/3 if 3 ∣ x, else floor(x*sqrt 3) = Nat.sqrt (3*x*x).
A306944(n) = least number of iterations to reach 1, or -1 if never. a(n) is the n-th (from 1)
number n' >= 1 with A306944(n') strictly larger than A306944(m) for all 1 <= m < n'.
-/

namespace OMA.S_oeis_a306978

/-- A306938. -/
def step (x : ℕ) : ℕ := if x % 3 = 0 then x / 3 else Nat.sqrt (3 * x * x)

open Classical in
/-- A306944: iterations needed to reach 1, or -1 if never. -/
noncomputable def iters (n : ℕ) : ℤ :=
  if h : ∃ k, step^[k] n = 1 then (Nat.find h : ℤ) else -1

/-- n is a record setter for A306944 (finite value, strictly above all earlier values). -/
def IsRecord (n : ℕ) : Prop :=
  1 ≤ n ∧ 0 ≤ iters n ∧ ∀ m, 1 ≤ m → m < n → iters m < iters n

/-- A306978 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

theorem main : ∀ n : ℕ, 2 ≤ n →
    Real.sqrt 3 < (a n : ℝ) / (a (n - 1) : ℝ) ∧ (a n : ℝ) / (a (n - 1) : ℝ) ≤ 3 := by
  sorry

end OMA.S_oeis_a306978
