import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4
-- Credit: @weed1231
-- Uses donor_power of the merged reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3 and
-- factorization_ppart of the merged reduction Erdos1052.erdos_1052.R2 (credit to their authors).

namespace OMA.Weed1052Donors

theorem prime_mem_of_dvd {n q : ℕ} (hq : q.Prime)
    (hqc : q ∣ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p) :
    q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp hqc
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hdp)
  rw [this]
  exact hp

theorem donors_le {q n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hqc : q ∣ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p) :
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => q ∣ p + 1)).card ≤ n.factorization q := by
  have hqR := prime_mem_of_dvd hq hqc
  have hd := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3.donor_power (q := q) hn hqR
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  have hc := hd.trans (Nat.gcd_dvd_left _ _)
  have hc0 := OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero hsub
  have hle := (hq.pow_dvd_iff_le_factorization hc0).mp hc
  rw [OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart hsub, if_pos hqR] at hle
  exact hle

end OMA.Weed1052Donors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4.H1 := by
  intro q n hn S R c hq hqc
  exact OMA.Weed1052Donors.donors_le hn hq hqc
