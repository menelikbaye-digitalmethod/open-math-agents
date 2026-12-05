import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2
import Mathlib
-- Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H2: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Reusable stripped-residual lemmas for Erdos1052 Wave 5B (13 slots)
-/

namespace Scratch1052W5B

open scoped BigOperators

-- Family 3A: (1 + 2^a) * (1 + q^e) * ∏ (1+p) = 2^(a+1) * q^e * ∏ p
-- Family 3B: (2^a + 1) * ∏ (1+p) = 2^(a + 1 - k) * D * ∏ p
theorem strip_shift_closure :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ D ∨ r ∈ T := by
  intro D k a T _ _ hT hbal p hp r hr hr3 hrdvd
  have hprod : r ∣ 2 ^ (a + 1 - k) * D * (∏ s ∈ T, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (dvd_trans hrdvd (Finset.dvd_prod_of_mem _ hp)) _
  have hr2 : ¬ r ∣ 2 ^ (a + 1 - k) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h); omega
  rcases hr.dvd_mul.mp hprod with h2D | hTp
  · rcases hr.dvd_mul.mp h2D with h2 | hD
    · exact absurd h2 hr2
    · exact Or.inl hD
  · obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff _).mp hTp
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr (hT s hs).1).mp hrs) ▸ hs)

end Scratch1052W5B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H2 := Scratch1052W5B.strip_shift_closure
