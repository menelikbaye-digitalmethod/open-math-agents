import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1: every s ∈ S is an odd prime (it does not divide 2 ^ a c with a > 0),
-- so 2 ^ |S| ∣ ∏ (1 + s) ∣ 2 ^ (a + 1) · (c ∏ s) with c ∏ s odd; hence |S| ≤ a + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a c S ha hc hS u heq
  have hs2 : ∀ s ∈ S, s ≠ 2 := fun s hs h =>
    (hS s hs).2 (h ▸ Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') c)
  have hdvd1 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => ?_)
    obtain ⟨k, hk⟩ := (hS s hs).1.odd_of_ne_two (hs2 s hs)
    exact ⟨k + 1, by omega⟩
  have hdvd2 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have e : 2 * (2 ^ a * c) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by ring
    rw [← e, ← heq]
    exact Dvd.dvd.mul_left hdvd1 u
  have hodd : ¬ 2 ∣ c * ∏ s ∈ S, s := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
    · exact (Nat.not_even_iff_odd.2 hc) (even_iff_two_dvd.2 h)
    · obtain ⟨s, hs, h2s⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).1 h
      exact hs2 s hs ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS s hs).1).1 h2s).symm
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd)
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hcop.dvd_of_dvd_mul_right hdvd2)
