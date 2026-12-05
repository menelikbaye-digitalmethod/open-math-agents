import Mathlib

/-!
# OEIS A285804: composite numbers of the form 12k+5 or 12k+7

Source: https://oeis.org/A285804
Credit: Sudharsan Rajendiran

A285804 (offset 1) lists the composite numbers of the form `12k + 5` or `12k + 7`, in increasing
order: 55, 65, 77, 91, 115, ... The OEIS entry conjectures: let `r(n) = (a(n)-1)/(a(n)+1)` if
`a(n) mod 4 = 1`, and `r(n) = (a(n)+1)/(a(n)-1)` otherwise; then
`Product_{n>=1} r(n) = (28/27)(32/33)(38/39)(46/45)... = 1`.

Conventions: composite means `1 < m` and not prime. `a n = Nat.nth P (n - 1)` (offset 1; `Nat.nth`
is 0-indexed). The infinite product is taken in the natural order of the sequence, i.e. the
conjecture is stated as convergence of the partial products `∏_{n=1}^N r(n)` to `1` in `ℝ`.
-/

namespace OMA.S_oeis_a285804

/-- `m` is composite and congruent to 5 or 7 modulo 12. -/
def P (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime ∧ (m % 12 = 5 ∨ m % 12 = 7)

/-- A285804(n) for `n ≥ 1`: the `n`-th composite number of the form `12k+5` or `12k+7`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- The factor `r(n)` of the conjectured product. -/
noncomputable def r (n : ℕ) : ℝ :=
  if a n % 4 = 1 then ((a n : ℝ) - 1) / ((a n : ℝ) + 1) else ((a n : ℝ) + 1) / ((a n : ℝ) - 1)

theorem main :
    Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, r n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a285804
