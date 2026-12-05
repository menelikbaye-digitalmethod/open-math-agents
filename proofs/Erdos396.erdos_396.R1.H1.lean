import OMAReductions.R_Erdos396_erdos_396_R1

/- Reuses the witness and binary-splitting certificate from @CataP97 (#39261).
Build the divisibility chain before checking its numerical endpoint, using
Mathlib's descending-factorial product identity (also used in #39134).
This further shortens the 411-character proof independently submitted in #43659. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1.H1 := by
  intro k hk
  refine ⟨45153,
    (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (m := 5) (by omega))).trans ?_⟩
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide),
    Nat.factorial_eq_factorialBinarySplitting]
  decide +kernel
