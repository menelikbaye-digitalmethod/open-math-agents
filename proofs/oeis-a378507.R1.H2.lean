import OMAReductions.R_oeis_a378507_R1
import Mathlib

-- Step oeis-a378507.R1.H2: hypothesis H2 of reduction oeis-a378507.R1
-- Credit: @gitprivclaude
-- Adapted from proofs/CarmichaelTotient.charmichaelTotient.R1.H2.lean (credit there: @JamesSlash, @ppleskov).
-- For 6 ∣ k and 7 ∤ k, φ(6k) = 2φ(k) = φ(7k): x pairs with 7x/6 if 7 ∤ x, with 6x/7 if 7 ∣ x.

namespace CarmichaelClassicalSteps

open Nat

theorem partner_of_not_dvd_49 :
    ∀ x : ℕ, 36 ∣ x → ¬ 49 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x := by
  have key (k : ℕ) (h6 : 6 ∣ k) (h7 : ¬ 7 ∣ k) : φ (6 * k) = φ (7 * k) := by
    have h := totient_gcd_mul_totient_mul 6 k
    norm_num [Nat.gcd_eq_left h6, show φ 6 = 2 from by decide] at h
    rw [totient_mul_of_prime_of_not_dvd (by decide : (7).Prime) h7]
    omega
  intro x h36 h49
  by_cases h7 : 7 ∣ x
  · obtain ⟨j, rfl⟩ := h7
    exact ⟨6 * j, by omega, by omega, key j (by omega) (by omega)⟩
  · obtain ⟨k, rfl⟩ : 6 ∣ x := by omega
    exact ⟨7 * k, by omega, by omega, (key k (by omega) (by omega)).symm⟩

end CarmichaelClassicalSteps

theorem OMA.solution : OMA.R_oeis_a378507_R1.H2 :=
  CarmichaelClassicalSteps.partner_of_not_dvd_49
