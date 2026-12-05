import Mathlib

/-!
# OEIS A074976: a(n) = round(1/(sqrt(prime(n+1)) - sqrt(prime(n)))).

Source: https://oeis.org/A074976
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: for n>=4, a(n)>=2. More generally, for any m >=1, the set of k such that a(k)=m is finite.
-/

namespace OMA.S_oeis_a074976

/-- The `n`-th prime number (1-indexed). -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- `a(n) = round(1 / (sqrt(prime(n+1)) - sqrt(prime(n))))`. -/
noncomputable def a (n : ℕ) : ℤ :=
  round (1 / (Real.sqrt (nthPrime (n + 1) : ℝ) - Real.sqrt (nthPrime n : ℝ)))

/-- Conjecture: `a(n) ≥ 2` for all `n ≥ 4`, and for every `m ≥ 1`, `{k ≥ 1 | a(k) = m}` is finite. -/
theorem main :
    (∀ n : ℕ, 4 ≤ n → 2 ≤ a n) ∧
      (∀ m : ℕ, 1 ≤ m → {k : ℕ | 0 < k ∧ a k = (m : ℤ)}.Finite) := by sorry

end OMA.S_oeis_a074976
