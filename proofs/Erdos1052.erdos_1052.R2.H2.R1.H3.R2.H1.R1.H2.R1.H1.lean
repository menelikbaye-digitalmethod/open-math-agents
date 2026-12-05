import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1.H1: two suppliers would force r ^ 2 to divide the squarefree product of S

namespace OMA.P_Erdos1052_onesupplier

theorem step : ∀ (b u : ℕ) (S : Finset ℕ), b ≠ 0 →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
    ∀ r ∈ S, r ≠ 2 → (S.filter (fun p => r ∣ 1+p)).card ≤ 1 := by
  intro b u S hb hS heq r hr hr2
  by_contra hcon
  have hk : 2 ≤ (S.filter (fun p => r ∣ 1 + p)).card := by omega
  have hrp := (hS r hr).1
  have hdiv : ∏ p ∈ S, (1 + p) ∣ 2 * b * ∏ p ∈ S, p := ⟨u, by rw [← heq]; ring⟩
  have h1 : r ^ (S.filter (fun p => r ∣ 1 + p)).card ∣
      ∏ p ∈ S.filter (fun p => r ∣ 1 + p), (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have h2 : ∏ p ∈ S.filter (fun p => r ∣ 1 + p), (1 + p) ∣ ∏ p ∈ S, (1 + p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h3 : r ^ 2 ∣ 2 * b * ∏ p ∈ S, p := (pow_dvd_pow r hk).trans ((h1.trans h2).trans hdiv)
  have hc2 : Nat.Coprime r 2 := (Nat.coprime_primes hrp Nat.prime_two).2 hr2
  have hcb : Nat.Coprime r b := (Nat.Prime.coprime_iff_not_dvd hrp).2 (hS r hr).2
  have h4 : r ^ 2 ∣ ∏ p ∈ S, p :=
    (Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right hc2 hcb)).dvd_of_dvd_mul_left h3
  rw [← Finset.mul_prod_erase S (fun p => p) hr, pow_two] at h4
  have h5 : r ∣ ∏ p ∈ S.erase r, p := Nat.dvd_of_mul_dvd_mul_left hrp.pos h4
  obtain ⟨t, ht, hrt⟩ := (Prime.dvd_finset_prod_iff hrp.prime _).mp h5
  have h6 := (Nat.prime_dvd_prime_iff_eq hrp (hS t (Finset.mem_of_mem_erase ht)).1).mp hrt
  exact (Finset.ne_of_mem_erase ht) h6.symm

end OMA.P_Erdos1052_onesupplier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H1 :=
  OMA.P_Erdos1052_onesupplier.step
