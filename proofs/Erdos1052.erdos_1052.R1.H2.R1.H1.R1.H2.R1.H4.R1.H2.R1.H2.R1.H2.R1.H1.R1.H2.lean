import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn h11 P r hr q hq s hs hrq hrs
  by_contra hne
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  obtain ⟨hqn, _, hq1⟩ := Finset.mem_filter.mp hq
  obtain ⟨hsn, _, hs1⟩ := Finset.mem_filter.mp hs
  have hsm : s ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hsn⟩
  have h1 : (1 + q ^ n.factorization q) * (1 + s ^ n.factorization s) ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqn]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hsm)
  rw [hq1, hs1, pow_one, pow_one] at h1
  have hrp : r.Prime ∧ r ≠ 2 ∧ r ≠ 11 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have h2 : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hrq hrs).trans h1
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hrp.1 Nat.prime_two).2 hrp.2.1)
  have h3 : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
  exact hrp.2.2 ((h11 r).mp ⟨hrp.1, hrp.2.1, h3⟩)

