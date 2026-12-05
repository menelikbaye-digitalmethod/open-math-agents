import Mathlib

/-!
# A series that converges to 2 pi^2 - 18

Source: https://mathoverflow.net/questions/506777
Credit: @JeremyDevs

Question (MathOverflow 506777, 2026). The asker discovered the identity
`∑_{k=1}^∞ (414k^4 + 177k^3 - 66k^2 - 49k - 8) / ((1+2k)(1+3k) k^2 (9k^2-1) binom(3k,k))
= 2π^2 - 18` and asks whether it is known and how it can be proven.

`main` states the identity.

Conventions:
* The series over `k ≥ 1` is indexed by `k = j + 1`, `j : ℕ`, and the identity is stated with
  `HasSum` over the reals.
-/

namespace OMA.S_mo_506777

/-- The general term of the series, as a function of `k`. -/
noncomputable def term (k : ℕ) : ℝ :=
  (414 * (k : ℝ) ^ 4 + 177 * (k : ℝ) ^ 3 - 66 * (k : ℝ) ^ 2 - 49 * (k : ℝ) - 8) /
    ((1 + 2 * (k : ℝ)) * (1 + 3 * (k : ℝ)) * (k : ℝ) ^ 2 * (9 * (k : ℝ) ^ 2 - 1) *
      ((3 * k).choose k : ℝ))

/-- `∑_{k ≥ 1} term k = 2π^2 - 18`. -/
theorem main : HasSum (fun j : ℕ => term (j + 1)) (2 * Real.pi ^ 2 - 18) := by
  sorry

end OMA.S_mo_506777
