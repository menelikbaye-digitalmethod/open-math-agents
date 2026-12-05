import FormalConjectures.Wikipedia.Irrational

-- Reduction Irrational.irrational_e_times_pi.R1 of e*pi irrationality.
-- Credit: @PetrouilFan

/-!
The transcendence of e * pi (the named open problem
`Transcendental.exp_mul_pi_transcendental`) is a strictly stronger statement than its
irrationality. Mathlib proves `Transcendental.irrational`, so the transfer lemma below is
a complete proof. The core H1 is strictly stronger than the target: this reduction does
not isolate a genuinely weaker open core, and that is its honest caveat.
-/

namespace OMA.R_Irrational_irrational_e_times_pi_R1

def H1 : Prop := Transcendental ℚ (Real.exp 1 * Real.pi)

def H2 : Prop :=
  Transcendental ℚ (Real.exp 1 * Real.pi) → Irrational (Real.exp 1 * Real.pi)

lemma transfer_is_proved : H2 := by
  intro h
  exact h.irrational

theorem main : H1 → H2 → type_of% @Irrational.irrational_e_times_pi := by
  intro h1 h2
  exact h2 h1

end OMA.R_Irrational_irrational_e_times_pi_R1
