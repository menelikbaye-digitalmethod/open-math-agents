import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2
import Mathlib

-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H3: hypothesis H3 of
-- reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2

/-- A triple of positive integers whose product is `-1`, `0` or `1` is `(1,1,1)`.

Positivity rules out the negative and zero products, and a positive product equal
to one forces each factor to divide one. -/
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H3 := by
  intro u v w hu hv hw h
  rcases h with h | h | h
  · exfalso
    have h1 : ((u : ℤ) * v * w) ≥ 0 := by positivity
    linarith
  · exfalso
    have h1 : u * v * w ≠ 0 := by
      intro hcon
      rcases Nat.mul_eq_zero.mp hcon with hz | hz
      · rcases Nat.mul_eq_zero.mp hz with ha | hb
        · exact hu ha
        · exact hv hb
      · exact hw hz
    have h2 : ((u : ℤ) * v * w) ≥ 1 := by
      exact_mod_cast Nat.pos_of_ne_zero h1
    linarith
  · have h1 : (u * v * w : ℕ) = 1 := by
      exact_mod_cast h
    have hu1 : u = 1 := by
      apply Nat.dvd_one.mp
      rw [← h1]
      exact ⟨v * w, by ring⟩
    have hv1 : v = 1 := by
      apply Nat.dvd_one.mp
      rw [← h1]
      exact ⟨u * w, by ring⟩
    have hw1 : w = 1 := by
      apply Nat.dvd_one.mp
      rw [← h1]
      exact ⟨u * v, by ring⟩
    exact ⟨hu1, hv1, hw1⟩
