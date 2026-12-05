import OMAStatements.S_oeis_a378568

/-!
# OEIS A378568: an integer core with `Nat.log 2`

The statement is `a(n) = O(log n)`. `H2` is the integer core: a natural `C` with
`a(n) ≤ C · log₂ n` eventually, where `log₂ = Nat.log 2`. `H1` is the bridge: `2^(log₂ n) ≤ n`
and `log 2 > 1/2` give `log₂ n ≤ 2 log n`, so `a(n) ≤ 2C log n` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a378568_R1

open OMA.S_oeis_a378568

/-- Integer core: a natural `C` with `a(n) ≤ C · Nat.log 2 n` eventually. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, a n ≤ C * Nat.log 2 n

/-- Bridge: the integer core gives the statement with the natural logarithm. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, a n ≤ C * Nat.log 2 n) →
  (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => Real.log (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378568.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a378568_R1
