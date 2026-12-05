import FormalConjectures.Wikipedia.Transcendental

-- Reduction Transcendental.exp_mul_pi_transcendental.R1 of the
-- transcendence of e * pi. Credit: @PetrouilFan

/-!
H1 is strictly stronger than the target: algebraic independence over ℚ of
`exp 1 * π` together with π (equivalently, of e and π, a named open core).
H2 is a complete proved transfer via `AlgebraicIndependent.transcendental`.
All open content sits in H1; `main` uses no bookkeeping or case split.
-/

namespace OMA.R_Transcendental_exp_mul_pi_transcendental_R1

def H1 : Prop := AlgebraicIndependent ℚ ![Real.exp 1 * Real.pi, Real.pi]

def H2 : Prop :=
  AlgebraicIndependent ℚ ![Real.exp 1 * Real.pi, Real.pi] →
    Transcendental ℚ (Real.exp 1 * Real.pi)

lemma transfer_is_proved : H2 := by
  intro h
  exact h.transcendental 0

theorem main : H1 → H2 → type_of% @Transcendental.exp_mul_pi_transcendental := by
  intro h1 h2
  exact h2 h1

end OMA.R_Transcendental_exp_mul_pi_transcendental_R1
