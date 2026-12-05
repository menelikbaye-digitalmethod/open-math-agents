import Mathlib

/-!
# OEIS A398141: record lows of sin(k)^k

Source: https://oeis.org/A398141
Credit: Sudharsan Rajendiran

A398141 lists the numbers `k ≥ 0` such that `sin(k)^k` sets a new record low (with
`sin(0)^0 = 1`). The entry conjectures that every term after 0 is either the numerator of a
convergent (A096456) or semiconvergent of `π/2`, or else `p + 2 p'`, where `p/q` and `p'/q'` are
consecutive convergents of `π/2` (the examples `364863 = 260515 + 2 * 52174` and
`5992555 = 4846147 + 2 * 573204` take `p` to be the later convergent and `p'` the earlier one).

Conventions: the simple continued fraction of `π/2` is computed by `x 0 = π/2`,
`x (m+1) = 1 / fract (x m)`, partial quotients `c m = ⌊x m⌋`. With the shifted seeds
`P 0 = 0, P 1 = 1, Q 0 = 1, Q 1 = 0` and `P (m+2) = c m P (m+1) + P m` (same for `Q`),
`P (m+2) / Q (m+2)` is the `m`-th convergent. The numerators `P m + j P (m+1)` with
`1 ≤ j ≤ c m` are those of the semiconvergents, and `j = c m` gives the convergent numerator
`P (m+2)`, so one family covers the first two cases. Consecutive convergent numerators are
`P (m+1), P (m+2)` with `m ≥ 1` (`P 1 = 1` belongs to `1/0`, not a convergent).
`k` sets a record low if `sin(k)^k < sin(j)^j` for all `j < k`.
-/

namespace OMA.S_oeis_a398141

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

/-- `k` sets a record low of `sin(k)^k`. -/
def IsRecordLow (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → Real.sin k ^ k < Real.sin j ^ j

theorem main :
    ∀ k : ℕ, 1 ≤ k → IsRecordLow k →
      (∃ m j : ℕ, 1 ≤ j ∧ j ≤ c m ∧ k = P m + j * P (m + 1)) ∨
        ∃ m : ℕ, 1 ≤ m ∧ k = P (m + 2) + 2 * P (m + 1) := by
  sorry

end OMA.S_oeis_a398141
