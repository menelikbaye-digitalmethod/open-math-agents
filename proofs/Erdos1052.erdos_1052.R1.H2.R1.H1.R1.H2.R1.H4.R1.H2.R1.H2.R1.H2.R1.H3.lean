import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-! Shorter direct proof of the simple-child collision step. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3: if a simple prime r > 11 divided 1+q and 1+s for two distinct simple primes q, s, then r^2 would divide sigma*(n) = 2n (prod_eq_two_mul of reduction Erdos1052.erdos_1052.R1), hence n, contradicting that r is simple.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hn P r hr q hq s hs hrq hrs
  obtain ⟨hrn, hr11, hr1⟩ := Finset.mem_filter.mp hr
  obtain ⟨hqn, _, hq1⟩ := Finset.mem_filter.mp hq
  obtain ⟨hsn, _, hs1⟩ := Finset.mem_filter.mp hs
  by_contra hne
  have hn0 : n ≠ 0 := hn.2.ne'
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrn
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsm : s ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hsn⟩
  have h1 : (1 + q ^ n.factorization q) * (1 + s ^ n.factorization s) ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqn]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hsm)
  rw [hq1, hs1, pow_one, pow_one] at h1
  have h2 : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hrq hrs).trans h1
  have hr2 : r ≠ 2 := by omega
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hrp Nat.prime_two).2 hr2)
  have h3 : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
  have h4 := (Nat.Prime.pow_dvd_iff_le_factorization hrp hn0).mp h3
  omega
