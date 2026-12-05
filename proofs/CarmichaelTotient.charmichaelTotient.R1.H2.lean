import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1

-- Retains @JamesSlash's prime-factor exchange construction.
-- Uses @ppleskov's shared-key organization, also present in PR #18450.
-- The gcd-totient product formula handles the factors of 6 together.
open Nat in
theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1.H2 := by
  have key (k : ℕ) (h6 : 6 ∣ k) (h7 : ¬ 7 ∣ k) : φ (6 * k) = φ (7 * k) := by
    have h := totient_gcd_mul_totient_mul 6 k
    norm_num [Nat.gcd_eq_left h6, show φ 6 = 2 from by decide] at h
    rw [totient_mul_of_prime_of_not_dvd (by decide : (7).Prime) h7]
    omega
  intro n h36 h49
  by_cases h7 : 7 ∣ n
  · obtain ⟨j, rfl⟩ := h7
    exact ⟨6 * j, by omega, key j (by omega) (by omega)⟩
  · obtain ⟨k, rfl⟩ : 6 ∣ n := by omega
    exact ⟨7 * k, by omega, (key k (by omega) (by omega)).symm⟩
