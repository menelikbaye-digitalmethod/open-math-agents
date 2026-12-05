import FormalConjectures.Wikipedia.RiemannZetaValues

-- Reduction RiemannZetaValues.irrational_nine.R1 of zeta(9) irrationality.
-- Credit: @PetrouilFan

/-!
If the complex number `ζ(9)` coincides with a transcendental real, then it is irrational:
`Transcendental.irrational` is a theorem of Mathlib. The transcendental-real core is a strictly
stronger open statement; the transfer is proved here from the upstream theorem.
-/

namespace OMA.R_RiemannZetaValues_irrational_nine_R1

def H1 : Prop := ∃ x : ℝ, Transcendental ℚ x ∧ riemannZeta 9 = (x : ℂ)

def H2 : Prop :=
  (∃ x : ℝ, Transcendental ℚ x ∧ riemannZeta 9 = (x : ℂ)) →
    ∃ x : ℝ, Irrational x ∧ riemannZeta 9 = (x : ℂ)

lemma transfer_is_proved : H2 := by
  rintro ⟨x, hxtrans, hxeq⟩
  exact ⟨x, hxtrans.irrational, hxeq⟩

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_nine := by
  intro h1 h2
  exact h2 h1

end OMA.R_RiemannZetaValues_irrational_nine_R1
