import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The distinct prime divisors congruent to one modulo twice the exponent.
In these ten cases the respective counts are 1, 1, 1, 1, 2, 1, 1, 1, 2, 1. -/
private theorem primitive_divisor_count {a : ℕ} (ha : 10 ≤ a) (ha' : a ≤ 19) :
    ((2 ^ a + 1).primeFactors.filter (fun p => 2 * a ∣ p - 1)).card ≤ 2 := by
  interval_cases a <;> decide +kernel

/-- A primitive divisor in the required support is among the prime divisors
of the corresponding Fermat-type value in the same congruence class. -/
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3.H1 := by
  classical
  refine ⟨2, fun n _ => ?_⟩
  dsimp only
  intro ha ha' _
  refine (Finset.card_le_card ?_).trans (primitive_divisor_count ha ha')
  intro p hp
  obtain ⟨hpR, hdvd, _, hcong⟩ := Finset.mem_filter.mp hp
  have hp' := (Finset.mem_filter.mp hpR).1
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp', hdvd, by positivity⟩, hcong⟩
