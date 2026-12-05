import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4

/-! The Kummer count can use the fixed cutoff 2, since all higher carries vanish. -/

-- First proof: @intellicoins1 (#58880).
open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4.H1 := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ _ h => by simp [Nat.factorization_eq_zero_of_not_dvd h]⟩
  intro p n hp _ h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.log_lt_of_lt_pow' two_ne_zero (by omega : n + n < p ^ 2)),
    Nat.Ico_succ_singleton, filter_singleton]
  simp only [pow_one, ← two_mul]
  split_ifs <;> simp
