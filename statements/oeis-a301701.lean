import Mathlib

/-!
# OEIS A301701: Every integer is a coefficient of some (x-1)(x^2-1)...(x^m-1)

Source: https://oeis.org/A301701
Credit: Sudharsan Rajendiran

A301701(n) (offset 0) is the smallest positive integer `m` such that `n` appears as a coefficient
of the polynomial `P_m(x) = (x - 1)(x^2 - 1) ... (x^m - 1)`. The entry conjectures that all
integers appear as a coefficient of a polynomial `P_m(x)`; D. A. Corneth checked it for the first
`10^5` positive integers.

Conventions: `P m` is the product over `i = 1..m` in `ℤ[X]`, of degree `m(m+1)/2`; the
coefficients of `P m` are its coefficients of `X^k` for `0 ≤ k ≤ m(m+1)/2` (so a zero coefficient
must occur within the degree range). `a n` is defined via `sInf` (it is `0` if no such `m`
exists). The conjecture is stated for all integers `n`, positive or not, as in the entry.
-/

namespace OMA.S_oeis_a301701

open Polynomial

/-- `P_m(x) = (x - 1)(x^2 - 1) ... (x^m - 1)`. -/
noncomputable def P (m : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.Icc 1 m, (X ^ i - 1)

/-- `n` appears as a coefficient of `P_m`. -/
def IsCoeffOf (n : ℤ) (m : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ m * (m + 1) / 2 ∧ (P m).coeff k = n

/-- A301701(n): the smallest positive `m` such that `n` is a coefficient of `P_m`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ IsCoeffOf (n : ℤ) m}

theorem main : ∀ n : ℤ, ∃ m : ℕ, 1 ≤ m ∧ IsCoeffOf n m := by
  sorry

end OMA.S_oeis_a301701
