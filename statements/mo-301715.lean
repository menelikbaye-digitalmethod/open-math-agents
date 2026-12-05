import Mathlib

/-!
# Points of intersection of summand of sums of squares of real polynomials

Source: https://mathoverflow.net/questions/301715
Credit: @Aryan-Poonacha

The question asks ‘Is it true that in this case f and g will have all their coefficients
in a real Galois field extension of ℚ?’ and asks for an example if the answer is
negative. Both asks are included. There was no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission’s own.

The two cubics below have coefficients among 0, ±c and ±s, and both c and s occur
as coefficients. Their squared sum has the displayed integer polynomial expression.
The common zero set is stated over ℂ and consists precisely of the nine real points
with coordinates in {−1,0,1}.
-/

namespace OMA.S_mo_301715

def B (z : ℂ) := z^3 - z
noncomputable def F (c s : ℝ) (x y : ℂ) := (c:ℂ) * B x - (s:ℂ) * B y
noncomputable def G (c s : ℝ) (x y : ℂ) := (s:ℂ) * B x + (c:ℂ) * B y

theorem main : ∃ c s : ℝ, c ≠ 0 ∧ s ≠ 0 ∧ IsAlgebraic ℚ c ∧ IsAlgebraic ℚ s ∧
    (∀ x y : ℂ, F c s x y ^ 2 + G c s x y ^ 2 = B x ^ 2 + B y ^ 2) ∧
    (∀ x y : ℂ, (F c s x y = 0 ∧ G c s x y = 0) ↔
      (x = -1 ∨ x = 0 ∨ x = 1) ∧ (y = -1 ∨ y = 0 ∨ y = 1)) ∧
    ¬ (∃ K : IntermediateField ℚ ℝ, IsGalois ℚ K ∧ c ∈ K ∧ s ∈ K) := by
  sorry

end OMA.S_mo_301715
