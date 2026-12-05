import Mathlib

/-!
# Are the reals really a fraction field?

Source: https://mathoverflow.net/questions/162747
Credit: @bry789123-star

The post starts from the fact that the field of real numbers is the fraction
field of some strict subring `A ⊊ ℝ = Frac(A)`. That fact is what is stated
here: there is a subring `A` of `ℝ`, different from `ℝ`, such that `ℝ` is the
fraction field of `A`.
The post's wider question (whether the existence of such an `A` needs the axiom
of choice) is not what is stated.
-/

namespace OMA.S_mo_162747

theorem main : ∃ A : Subring ℝ, A ≠ ⊤ ∧ IsFractionRing A ℝ := by
  sorry

end OMA.S_mo_162747
