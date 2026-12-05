import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R1
-- Credit: @GodGMN
-- A prime t > max 2 c dividing 1 + q divides u * ∏ (1 + p) = 2 * b * ∏ p, and it is coprime
-- to 2 * b = 2 * 2 ^ a * c, so it divides ∏ p and hence is a member of S.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1.H1 := by
  intro c hc _ a S b u _ _ hSsub hSp heq q hq p r hp hr hpr hlt
  have hcpos : 0 < c := hc.pos
  have key : ∀ t : ℕ, t.Prime → t ∣ 1 + q → max 2 c < t → t ∈ S := by
    intro t ht htq htbig
    have h2 : 2 < t := lt_of_le_of_lt (le_max_left 2 c) htbig
    have hct : c < t := lt_of_le_of_lt (le_max_right 2 c) htbig
    have h1 : t ∣ ∏ p ∈ S, (1 + p) := htq.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hq)
    have h3 : t ∣ (2 * b) * ∏ p ∈ S, p := by
      rw [← heq]; exact h1.mul_left u
    have hn2 : ¬ t ∣ 2 := fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    rcases (Nat.Prime.dvd_mul ht).mp h3 with h | h
    · exfalso
      rcases (Nat.Prime.dvd_mul ht).mp h with h | h
      · exact hn2 h
      · rcases (Nat.Prime.dvd_mul ht).mp h with h | h
        · exact hn2 (ht.dvd_of_dvd_pow h)
        · exact absurd (Nat.le_of_dvd hcpos h) (by omega)
    · obtain ⟨s, hs, hts⟩ := (Prime.dvd_finset_prod_iff ht.prime _).mp h
      have : t = s := (Nat.prime_dvd_prime_iff_eq ht (hSp s hs).1).mp hts
      exact this ▸ hs
  have hpbig : max 2 c < p := lt_of_lt_of_le hlt (min_le_left p r)
  have hrbig : max 2 c < r := lt_of_lt_of_le hlt (min_le_right p r)
  refine ⟨key p hp (Dvd.dvd.trans (dvd_mul_right p r) hpr) hpbig,
    key r hr (Dvd.dvd.trans (dvd_mul_left r p) hpr) hrbig, ?_⟩
  have hp2 : 2 < p := lt_of_le_of_lt (le_max_left 2 c) hpbig
  have hr2 : 2 < r := lt_of_le_of_lt (le_max_left 2 c) hrbig
  have hpo : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hro : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hSsub hq)).1
  have hqodd : q % 2 = 1 := by
    rcases (hSp q hq).1.eq_two_or_odd with h | h <;> omega
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_right hpo hro)
    (by omega) hpr
