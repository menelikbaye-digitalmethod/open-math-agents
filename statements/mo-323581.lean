import Mathlib

/-!
# Ascending chain condition on radical ideals for formal power series rings

Source: https://mathoverflow.net/questions/323581

All rings are commutative with unity. By Ohm and Pendleton (1968, Theorem 2.5), if a commutative
ring `R` satisfies the ascending chain condition on radical ideals (equivalently, `Spec R` is a
Noetherian topological space), then so does the polynomial ring `R[X]`.
Question: If `R` satisfies the ascending chain condition on radical ideals, must the formal power
series ring `R[[X]]` also satisfy the ascending chain condition on radical ideals?

Conventions:
* `HasACCRadical R` states that every monotone sequence of radical ideals of `R` stabilizes.
* `main` states the affirmative answer; a disproof exhibits a counterexample.
-/

namespace OMA.S_mo_323581

/-- A commutative ring satisfies the ascending chain condition on radical ideals. -/
def HasACCRadical (R : Type*) [CommRing R] : Prop :=
  ∀ I : ℕ → Ideal R, Monotone I → (∀ n, (I n).IsRadical) →
    ∃ N : ℕ, ∀ n ≥ N, I n = I N

/-- Affirmative answer to MathOverflow 323581: if `R` has a.c.c. on radical ideals,
then so does `R[[X]]`. -/
theorem main :
    ∀ (R : Type) [CommRing R], HasACCRadical R → HasACCRadical (PowerSeries R) := by
  sorry

end OMA.S_mo_323581
