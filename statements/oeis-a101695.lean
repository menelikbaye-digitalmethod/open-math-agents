import Mathlib

/-!
# A101695: a(n) = n-th n-almost prime.

Source: https://oeis.org/A101695
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture (Robert G. Wilson v): `lim_{n -> ∞} a(n + 1) / a(n) = 2`.
Stronger conjecture: `a(n) / (n * 2^n)` is polylogarithmic in `n`, i.e., there exist real
numbers `b < c` such that `(log n)^b < a(n) / (n * 2^n) < (log n)^c` for all sufficiently
large `n`.
-/

namespace OMA.S_oeis_a101695

/-- `m` is a `k`-almost prime if `m ≥ 1` and `m` has exactly `k` prime factors counted with
multiplicity. -/
def IsAlmostPrime (k m : ℕ) : Prop :=
  1 ≤ m ∧ m.primeFactorsList.length = k

/-- The `n`-th `n`-almost prime (1-indexed, for `n ≥ 1`; `a 0 = 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.nth (IsAlmostPrime n) (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds 2) ∧
    ∃ b c : ℝ, b < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (Real.log (n : ℝ)) ^ b < (a n : ℝ) / ((n : ℝ) * 2 ^ n) ∧
        (a n : ℝ) / ((n : ℝ) * 2 ^ n) < (Real.log (n : ℝ)) ^ c := by
  sorry

end OMA.S_oeis_a101695
