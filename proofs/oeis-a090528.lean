import OMAStatements.S_oeis_a090528
import Mathlib

open OMA.S_oeis_a090528 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090528.main := by
  intro i hi
  have hN : 4 ≤ (i + 1) ^ (i + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (i + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (i + 1) ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : ∃ p : ℕ, p.Prime ∧ ((i + 1) ^ (i + 1) / p).Prime := by
    generalize (i + 1) ^ (i + 1) = N at hN
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 4) (by omega)
    refine ⟨p, hp, ?_⟩
    have h2 : 2 ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have h4 : N / p < 4 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    have hc : N / p = 2 ∨ N / p = 3 := by omega
    rcases hc with hc | hc <;> rw [hc] <;> norm_num
  unfold a leastWitness
  rw [dif_pos h]
  exact (Nat.find_spec h).2.ne_zero
