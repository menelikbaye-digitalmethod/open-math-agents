import Mathlib

/-!
# OEIS A281910: least coefficient bound for p(x)/(1-x)^n with p a ±1 power series

Source: https://oeis.org/A281910
Credit: Sudharsan Rajendiran

A281910(n) is the minimum possible value of the largest absolute value of the coefficients of
`p(x)/(1-x)^n`, over all power series `p` whose coefficients are all `+1` or `-1`. Known values are
`1, 1, 1, 2, 8, 40, 268` for `n = 0..6`. The entry states that `a(7) ≥ 2124` is known and that
`2124` is conjectured to be the true value; we state the conjecture `a(7) = 2124`.

Conventions: `p` is given by its coefficient function `s : ℕ → ℤ` with every `s k = 1 ∨ s k = -1`;
`q = p/(1-x)^n` is the formal power series over `ℤ` with `q * (1 - X)^n = p`. `a n` is the least
`M : ℕ` such that some such `p` has all coefficients of `q` bounded by `M` in absolute value
(`sInf` over `ℕ`; the claimed value `2124` is in particular attained).
-/

namespace OMA.S_oeis_a281910

open PowerSeries

/-- `M` bounds all coefficients of `p(x)/(1-x)^n` in absolute value for some `±1` power series `p`. -/
def Achievable (n M : ℕ) : Prop :=
  ∃ s : ℕ → ℤ, (∀ k, s k = 1 ∨ s k = -1) ∧
    ∃ q : PowerSeries ℤ, q * (1 - X) ^ n = PowerSeries.mk s ∧ ∀ k, |coeff k q| ≤ (M : ℤ)

/-- A281910(n): the minimum over `±1` power series `p` of the largest absolute value of a
coefficient of `p(x)/(1-x)^n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {M : ℕ | Achievable n M}

theorem main : a 7 = 2124 := by
  sorry

end OMA.S_oeis_a281910
