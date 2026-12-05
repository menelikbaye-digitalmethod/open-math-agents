import Mathlib

/-!
# OEIS A264613: roots of Shevelev up-down polynomials at m = -1

Source: https://oeis.org/A264613
Credit: Sudharsan Rajendiran

A264613 lists the numbers `n` such that the Shevelev polynomial `{m, n}` has a root at `m = -1`.
Peter J. C. Moses conjectured (Dec 12 2015) the g.f.
`(2 + 5x + 8x^2 + x^3 - 2x^4 - 8x^5) / (1 - 5x^3 + 4x^6)`.
The constant term of this rational function is `2 = a(1)`, so it is the series
`Sum_{n>=1} a(n) x^(n-1)`; we state it as an identity of formal power series over `ℚ` with the
denominator multiplied across, the coefficient of `x^i` being `a(i+1)`.

Conventions (following the Mathematica program of the entry): for `k` with binary 1-bits at
positions `t_1, ..., t_r` (counted from `1` at the least significant bit), the polynomial is
`{x, k} = (-1)^r + Sum_j {t_j, k - 2^(t_j - 1)} * binom(x, t_j)`, where `binom(x, t)` is the
generalized binomial coefficient `x (x-1) ... (x-t+1) / t!`. We evaluate it as a function
`ℚ → ℚ` (`P k x`), using a fuel argument: each recursive call strictly decreases `k`, so fuel
`k + 1` suffices. The terms are the `k` with `P k (-1) = 0`, listed increasingly (`Nat.nth`,
with `a(n) = Nat.nth _ (n - 1)` for the offset `1`).
-/

namespace OMA.S_oeis_a264613

/-- The generalized binomial coefficient `x (x-1) ... (x-t+1) / t!` for rational `x`. -/
noncomputable def binom (x : ℚ) (t : ℕ) : ℚ :=
  (descPochhammer ℚ t).eval x / (t.factorial : ℚ)

/-- The positions `t ≥ 1` (counted from `1` at the least significant bit) of the 1-bits of `k`. -/
def bits (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun t => 1 ≤ t ∧ k.testBit (t - 1))

/-- Fuel-bounded evaluation of the Shevelev polynomial `{x, k}`. -/
noncomputable def Q : ℕ → ℕ → ℚ → ℚ
  | 0, _, _ => 0
  | fuel + 1, k, x =>
      (-1) ^ (bits k).card + ∑ t ∈ bits k, Q fuel (k - 2 ^ (t - 1)) (t : ℚ) * binom x t

/-- The Shevelev polynomial `{x, k}` evaluated at `x`. -/
noncomputable def P (k : ℕ) (x : ℚ) : ℚ := Q (k + 1) k x

/-- The defining property of A264613: `{m, k}` vanishes at `m = -1`. -/
def IsTerm (k : ℕ) : Prop := P k (-1) = 0

open PowerSeries in
theorem main :
    (PowerSeries.mk fun i => (Nat.nth IsTerm i : ℚ)) * (1 - 5 * X ^ 3 + 4 * X ^ 6) =
      2 + 5 * X + 8 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 := by
  sorry

end OMA.S_oeis_a264613
