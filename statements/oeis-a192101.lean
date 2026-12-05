import Mathlib

/-!
# OEIS A192101: least number requiring n signed terms of the form 2^k-1

Source: https://oeis.org/A192101
Credit: @max-otc

Claim: a(n) = 4^n/3 + O(1), where a(n) is the least positive integer whose minimal
representation as a sum of signed terms 2^k-1 (k ≥ 1) needs exactly n terms.
Conventions: offset 1; the minimal term count A192099(i) is defined via sInf; the
statement is the IsBigO form of a(n) - 4^n/3 = O(1) as n tends to infinity.
-/

namespace OMA.S_oeis_a192101

/-- `m` is a sum of `n` signed terms `±(2^k - 1)` with `k ≥ 1`. -/
def Rep (m : ℤ) (n : ℕ) : Prop :=
  ∃ k : Fin n → ℕ, ∃ s : Fin n → ℤ,
    (∀ i, s i = 1 ∨ s i = -1) ∧ ∑ i, s i * (2 ^ (k i + 1) - 1) = m

/-- A192099(i): minimal number of signed terms 2^k-1 needed to express i. -/
noncomputable def minTerms (i : ℕ) : ℕ := sInf {n : ℕ | Rep (i : ℤ) n}

/-- A192101(n): least positive i with minTerms i = n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {i : ℕ | 0 < i ∧ minTerms i = n}

theorem main :
    (fun n : ℕ => (a n : ℝ) - (4 : ℝ) ^ n / 3) =O[Filter.atTop] (fun _ : ℕ => (1 : ℝ)) := by
  sorry

end OMA.S_oeis_a192101
