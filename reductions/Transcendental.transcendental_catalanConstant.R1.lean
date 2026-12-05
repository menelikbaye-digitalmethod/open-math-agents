import FormalConjectures.Wikipedia.Transcendental

-- Reduction Transcendental.transcendental_catalanConstant.R1 of the
-- transcendence of Catalan's constant. Credit: @PetrouilFan

/-!
H1 is strictly stronger than the target: algebraic independence over ℚ of
Catalan's constant together with π. H2 is a complete proved transfer --
`AlgebraicIndependent.transcendental` extracts transcendence of the first
member of an algebraically independent family. The whole open content sits in
H1; `main` uses no bookkeeping or case split.
-/

namespace OMA.R_Transcendental_transcendental_catalanConstant_R1

def H1 : Prop := AlgebraicIndependent ℚ ![catalanConstant, Real.pi]

def H2 : Prop :=
  AlgebraicIndependent ℚ ![catalanConstant, Real.pi] → Transcendental ℚ catalanConstant

lemma transfer_is_proved : H2 := by
  intro h
  exact h.transcendental 0

theorem main : H1 → H2 → type_of% @Transcendental.transcendental_catalanConstant := by
  intro h1 h2
  exact h2 h1

end OMA.R_Transcendental_transcendental_catalanConstant_R1
