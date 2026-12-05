import Mathlib

/-!
# OEIS A262228: Asymptotic growth of the greedy deficiency sequence

Source: https://oeis.org/A262228

The conjecture says that log(a(n)) is asymptotic to exp(u*n+v) for some
u>0 and v. The reported numerical values of u and v are approximate.
-/

namespace OMA.S_oeis_a262228

/-- Use the candidate prime in the product tested for deficiency,
as in the examples and programs in the source. -/
noncomputable def next (previous product : ℕ) : ℕ :=
  sInf {p : ℕ | previous < p ∧ p.Prime ∧
    (∑ d ∈ (product * p).properDivisors, d) < product * p}

/-- State after n prime selections, containing the most recently chosen
integer and the cumulative product. -/
noncomputable def state : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let (previous, product) := state n
    let p := next previous product
    (p, product * p)

theorem main : ∃ u v : ℝ, 0 < u ∧
    Filter.Tendsto
      (fun n : ℕ => Real.log ((state n).1 : ℝ) / Real.exp (u * (n : ℝ) + v))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a262228
