import OMAReductions.R_oeis_a000276_R1

-- Step oeis-a000276.R1.H2: hypothesis H2 of reduction oeis-a000276.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a000276

lemma oma_a276_a_eq (m : ℕ) :
    a (m + 2) = (Nat.factorial (m + 1) : ℚ) * (harmonic m - 1) := by
  simp [a]

theorem OMA.solution : OMA.R_oeis_a000276_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 7 - 1 = (m + 4) + 2 by omega, show m + 7 - 2 = (m + 3) + 2 by omega,
    show m + 7 - 3 = (m + 2) + 2 by omega,
    show m + 7 = (m + 5) + 2 by omega, oma_a276_a_eq, oma_a276_a_eq, oma_a276_a_eq, oma_a276_a_eq]
  simp only [Nat.factorial_succ, harmonic_succ]
  push_cast
  have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
  have h3 : (m : ℚ) + 1 + 1 + 1 ≠ 0 := by positivity
  have h4 : (m : ℚ) + 1 + 1 + 1 + 1 ≠ 0 := by positivity
  have h5 : (m : ℚ) + 1 + 1 + 1 + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring
