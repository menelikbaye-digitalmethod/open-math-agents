import OMAReductions.R_oeis_a378507_R1

-- Step oeis-a378507.R1.H3: hypothesis H3 of reduction oeis-a378507.R1
-- Credit: @ehsanmok
-- Adapted from the merged proof of CarmichaelTotient.charmichaelTotient.R1.H3 (by JamesSlash and Pavel Pleskov).

open Nat in
theorem OMA.solution : OMA.R_oeis_a378507_R1.H3 := by
  have key (k : ℕ) (h6 : 42 ∣ k) (h7 : ¬ 43 ∣ k) : φ (42 * k) = φ (43 * k) := by
    have h := totient_gcd_mul_totient_mul 42 k
    norm_num [Nat.gcd_eq_left h6, show φ 42 = 12 from by decide] at h
    rw [totient_mul_of_prime_of_not_dvd (by decide : (43).Prime) h7]
    omega
  intro n h36 h49 h
  by_cases h43 : 43 ∣ n
  · obtain ⟨j, rfl⟩ := h43
    exact ⟨42 * j, by omega, by omega, key j (by omega) (by omega)⟩
  · obtain ⟨k, rfl⟩ : 42 ∣ n := by omega
    exact ⟨43 * k, by omega, by omega, (key k (by omega) (by omega)).symm⟩
