import Mathlib

/-!
# OEIS A380974: numbers k such that k(k-1) has exactly two distinct decimal digits

Source: https://oeis.org/A380974
Credit: Sudharsan Rajendiran

A380974 lists, in increasing order, the numbers `k` such that the decimal expansion of `k(k-1)` is
composed of exactly two different digits (offset 1, so `a(1) = 4`). The OEIS entry conjectures the
closed forms, for `k ≥ 0`, `a(20+5k) = (10^(3+k)+2)/6`, `a(21+5k) = (10^(3+k)+2)/3`,
`a(22+5k) = (2*10^(3+k)+1)/3`, `a(23+5k) = 10^(3+k)`, `a(24+5k) = 10^(3+k)+1`, and the g.f.
`N(x)/(1 - 11x^5 + 10x^10)` with the degree-29 numerator `N` given there. We state both: the closed
forms (the divisions are exact, so natural-number division is used) and the g.f. as an identity of
formal power series over `ℤ` with the denominator multiplied across, the series being
`Sum_{n>=1} a(n) x^n` (coefficient `0` at `n = 0`).

Conventions: the set of digits of `m` is `(Nat.digits 10 m).toFinset` (for `m = 0` it is empty, as
in the OEIS PARI program); `a n` is the `n`-th qualifying `k` counting from `n = 1`, i.e.
`Nat.nth P (n - 1)`.
-/

namespace OMA.S_oeis_a380974

/-- `k(k-1)` is composed of exactly two different decimal digits. -/
def P (k : ℕ) : Prop := (Nat.digits 10 (k * (k - 1))).toFinset.card = 2

/-- A380974(n) for `n ≥ 1`: the `n`-th number `k` (in increasing order) satisfying `P`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

open PowerSeries in
theorem main :
    (∀ k : ℕ, a (20 + 5 * k) = (10 ^ (3 + k) + 2) / 6 ∧ a (21 + 5 * k) = (10 ^ (3 + k) + 2) / 3 ∧
      a (22 + 5 * k) = (2 * 10 ^ (3 + k) + 1) / 3 ∧ a (23 + 5 * k) = 10 ^ (3 + k) ∧
      a (24 + 5 * k) = 10 ^ (3 + k) + 1) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - 11 * X ^ 5 + 10 * X ^ 10) =
      4 * X + 5 * X ^ 2 + 6 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 - 35 * X ^ 6 - 45 * X ^ 7 - 55 * X ^ 8
        - 60 * X ^ 9 - 64 * X ^ 10 - 34 * X ^ 11 - 28 * X ^ 12 - 27 * X ^ 13 - 50 * X ^ 14
        - 109 * X ^ 15 - 107 * X ^ 16 - 152 * X ^ 17 - 163 * X ^ 18 - 425 * X ^ 19 - 418 * X ^ 20
        - 274 * X ^ 21 - 113 * X ^ 22 + 229 * X ^ 23 + 109 * X ^ 24 + 580 * X ^ 25 + 440 * X ^ 26
        + 330 * X ^ 27 + 10 * X ^ 28 + 410 * X ^ 29 := by
  sorry

end OMA.S_oeis_a380974
