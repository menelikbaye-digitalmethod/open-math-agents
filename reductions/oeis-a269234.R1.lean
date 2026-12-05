import OMAStatements.S_oeis_a269234

/-!
# OEIS A269234: an integer core with `Nat.log 3`

The statement says that almost always (natural density one) the record gap `a(n)` is below
`4 (log e(n))^2`, where `e(n)` is the prime ending the gap. `H2` is the integer core: almost always
`a(n) < 4 (log₃ e(n))^2`, with `log₃ = Nat.log 3`. `H1` is the bridge: `3^(log₃ p) ≤ p` and
`log 3 > 1` give `log₃ p ≤ log p`, so the core property implies the real one at every index, and
a property implied pointwise by a density-one property has density one (its counts lie between
the smaller counts and `N`).
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a269234_R1

open OMA.S_oeis_a269234

/-- Integer core: almost always `a(n) < 4 (Nat.log 3 (e n))^2`. -/
def H2 : Prop :=
  AlmostAlways (fun n => a n < 4 * Nat.log 3 (e n) ^ 2)

/-- Bridge: the `Nat.log 3` density statement gives the natural-logarithm one. -/
def H1 : Prop :=
  (AlmostAlways (fun n => a n < 4 * Nat.log 3 (e n) ^ 2)) →
  AlmostAlways (fun n => (a n : ℝ) < 4 * Real.log (e n) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269234.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a269234_R1
