import Mathlib

/-!
# OEIS A382815: records of |sin(k)^k|

Source: https://oeis.org/A382815
Credit: Sudharsan Rajendiran

A382815 lists the positive integers `k` such that `|sin(k)^k|` sets a new record. Jwalin Bhatt
conjectures (Aug 2026) that every term is either the numerator of an odd-denominator convergent
(A096456) or an odd-denominator semiconvergent of `π/2`.

Conventions: the simple continued fraction of `π/2` is computed by `x 0 = π/2`,
`x (m+1) = 1 / fract (x m)`, partial quotients `c m = ⌊x m⌋`. With the shifted seeds
`P 0 = 0, P 1 = 1, Q 0 = 1, Q 1 = 0` and `P (m+2) = c m P (m+1) + P m` (same for `Q`),
`P (m+2) / Q (m+2)` is the `m`-th convergent. The fractions `(P m + j P (m+1)) / (Q m + j Q (m+1))`
with `1 ≤ j ≤ c m` are the semiconvergents; `j = c m` gives the convergent `P (m+2) / Q (m+2)`,
so this one family covers both cases of the conjecture (these fractions are in lowest terms).
`k` sets a record if `1 ≤ k` and `|sin j|^j < |sin k|^k` for all `1 ≤ j < k`.
We state: every record `k` is `P m + j P (m+1)` for some `m` and `1 ≤ j ≤ c m` with odd
denominator `Q m + j Q (m+1)`.
-/

namespace OMA.S_oeis_a382815

/-- Complete quotients of the continued fraction of `π/2`. -/
noncomputable def x : ℕ → ℝ
  | 0 => Real.pi / 2
  | m + 1 => (Int.fract (x m))⁻¹

/-- Partial quotients of `π/2`. -/
noncomputable def c (m : ℕ) : ℕ := ⌊x m⌋₊

/-- Convergent numerators, shifted: `P (m+2)` is the `m`-th numerator. -/
noncomputable def P : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => c m * P (m + 1) + P m

/-- Convergent denominators, shifted: `Q (m+2)` is the `m`-th denominator. -/
noncomputable def Q : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | m + 2 => c m * Q (m + 1) + Q m

/-- `k` sets a record of `|sin(k)^k|`. -/
def IsRecord (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → |Real.sin j| ^ j < |Real.sin k| ^ k

theorem main :
    ∀ k : ℕ, IsRecord k →
      ∃ m j : ℕ, 1 ≤ j ∧ j ≤ c m ∧ k = P m + j * P (m + 1) ∧ Odd (Q m + j * Q (m + 1)) := by
  sorry

end OMA.S_oeis_a382815
