import Mathlib

/-!
# OEIS A341756: records in A341755

Source: https://oeis.org/A341756
Credit: @max-otc

Claim: for all n ≥ 1 except n = 6, |a(n+3)/10 - a(n)| ≤ 10, where a(n) is the n-th record of A341755 (offset 1).
Conventions: A341755 has offset 0. For a start n, let m be the number of consecutive pairs (k,k+1), k = n, n+1, ..., such that
the sum 2k+1 shares a digit with k or k+1. A341755(n) = m+1 if m ≥ 1, else 0 (matches data 2,0,0,...,5,4,3,2).
Records are values strictly greater than all earlier terms; a(n) is the n-th one (n ≥ 1).
Not stated here: the specific closed forms a(3n+6) = 3...350 and a(3n+7) = 16...670 (only the first inequality part is the stated conjecture).
-/

namespace OMA.S_oeis_a341756

/-- The pair (k,k+1) is good: the sum 2k+1 shares a digit with k or with k+1. -/
def good (k : ℕ) : Prop :=
  ∃ d, d ∈ Nat.digits 10 (2 * k + 1) ∧ (d ∈ Nat.digits 10 k ∨ d ∈ Nat.digits 10 (k + 1))

/-- Number of consecutive good pairs starting at n. -/
noncomputable def run (n : ℕ) : ℕ := sInf {j | ¬ good (n + j)}

/-- A341755 (offset 0). -/
noncomputable def A341755 (n : ℕ) : ℕ := if run n = 0 then 0 else run n + 1

/-- The set of record values of A341755. -/
def recSet : Set ℕ := {v | ∃ k, A341755 k = v ∧ ∀ m < k, A341755 m < v}

/-- A341756 with offset 1: the n-th record. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun v => v ∈ recSet) (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 6 →
    |((a (n + 3) : ℚ) / 10 - (a n : ℚ))| ≤ 10 := by
  sorry

end OMA.S_oeis_a341756
