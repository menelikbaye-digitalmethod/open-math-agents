import FormalConjectures.Wikipedia.Transcendental

-- Credit: @PetrouilFan

open Real

/-!
# Algebraic independence core for exp one plus pi

The target asks whether exp one plus pi is transcendental. H1 asserts the strictly stronger
open core that the pair consisting of exp one plus pi and pi is algebraically independent over
the rationals. H2 is a completely proved transfer: Mathlib's AlgebraicIndependent.transcendental
extracts transcendence of the first coordinate. No new mathematical input is assumed.
-/

namespace OMA.R_Transcendental_exp_add_pi_transcendental_R1

def H1 : Prop := AlgebraicIndependent ℚ ![exp 1 + π, π]

def H2 : Prop :=
  AlgebraicIndependent ℚ ![exp 1 + π, π] →
    Transcendental ℚ (exp 1 + π)

lemma transfer_is_proved : H2 := by
  intro h
  exact h.transcendental 0

theorem main : H1 → H2 → type_of% @Transcendental.exp_add_pi_transcendental := by
  intro h1 h2
  exact h2 h1

end OMA.R_Transcendental_exp_add_pi_transcendental_R1
