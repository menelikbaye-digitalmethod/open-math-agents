import OMAReductions.R_oeis_a109095_R1_H2_R1

-- Step oeis-a109095.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a109095.R1.H2.R1
-- Credit: @cee4rd
-- H1 := ∀ N a b : ℕ, 2 ≤ a → a < N → 2 ≤ b → b < N →     Nat.factorial N = Nat.factorial a * Nat.factorial b → a ≤ b →     ¬ ∃ p : ℕ, p.Prime ∧ b < p ∧ p ≤ N

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R1.H1 := by
  rintro N a b - - - - hf hab ⟨p, pp, hbp, hpN⟩
  have h1 : p ∣ Nat.factorial N := pp.dvd_factorial.mpr hpN
  rw [hf] at h1
  rcases pp.dvd_mul.mp h1 with h | h
  · have := pp.dvd_factorial.mp h
    omega
  · have := pp.dvd_factorial.mp h
    omega
