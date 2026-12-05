import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3
-- Credit: @Oceanswave
/-! A connected finite graph is nonempty, so `s = Nat.sqrt (|V| - 1)` satisfies `s ^ 2 < |V|`, hence `s < √|V|` and `s + 1 ≤ ⌈√|V|⌉₊`. -/

theorem OMA.solution :
    OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H1 := by
  intro h V _ G hG
  refine (h G hG).trans ?_
  rw [Nat.add_one_le_ceil_iff]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hsq : Nat.sqrt (Fintype.card V - 1) ^ 2 < Fintype.card V := by
    have hle : Nat.sqrt (Fintype.card V - 1) ^ 2 ≤ Fintype.card V - 1 :=
      Nat.sqrt_le' (Fintype.card V - 1)
    omega
  have hsqR : (Nat.sqrt (Fintype.card V - 1) : ℝ) ^ 2 < (Fintype.card V : ℝ) := by
    exact_mod_cast hsq
  have hsqrt_sq : Real.sqrt (Fintype.card V : ℝ) ^ 2 = (Fintype.card V : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hsqrt_nn : 0 ≤ Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_nonneg _
  have hs_nn : 0 ≤ (Nat.sqrt (Fintype.card V - 1) : ℝ) := Nat.cast_nonneg _
  nlinarith
