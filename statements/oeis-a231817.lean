import Mathlib

/-!
# OEIS A231817

A231817 is the multiplicative digital root of the decimal concatenation of all
positive divisors of `n`. Jaroslav Krizek conjectures that this root
is zero for almost all positive integers.

The product of the digits of the concatenation is the product of the individual
digit products. The predicate below starts at that first product and asks if
repeating the digit product reaches zero. Natural density is expressed by the
proportion of exceptions among the first `N` positive integers.

Source: https://oeis.org/A231817
-/

namespace OMA.S_oeis_a231817

/-- A multiplicative digital-root iteration fixes a single decimal digit. -/
def digitStep (m : ℕ) : ℕ :=
  if m < 10 then m else (Nat.digits 10 m).prod

/-- The multiplicative digital root of the concatenated divisors of `n` is zero. -/
def rootIsZero (n : ℕ) : Prop :=
  ∃ k : ℕ, digitStep^[k] (∏ d ∈ n.divisors, (Nat.digits 10 d).prod) = 0

/-- The number of exceptions among the integers from 1 through `N`. -/
noncomputable def exceptions (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => ¬ rootIsZero n).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (exceptions N : ℝ) / N) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a231817
