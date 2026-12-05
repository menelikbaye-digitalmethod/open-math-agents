import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R2.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R2.
-- Credit: @weed1231
-- Uses the merged parent valuation_budget theorem.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2.H1 := by
  classical
  intro n hn P q hq s hs r hr hdq hds
  by_contra hne
  have hP (t : ℕ) (ht : t ∈ P) : t ∈ n.primeFactors ∧ n.factorization t = 1 :=
    ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.2⟩
  have hprime : r.Prime := Nat.prime_of_mem_primeFactors (hP r hr).1
  have budget := OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.valuation_budget
    hn hP (Finset.mem_filter.mp hr).2.1
  rw [(hP r hr).2] at budget
  have hqpos : 1 ≤ (q + 1).factorization r :=
    Nat.succ_le_iff.mpr (hprime.factorization_pos_of_dvd (by omega) hdq)
  have hspos : 1 ≤ (s + 1).factorization r :=
    Nat.succ_le_iff.mpr (hprime.factorization_pos_of_dvd (by omega) hds)
  have hpair : ({q, s} : Finset ℕ) ⊆ P := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hq
    · exact hs
  have hsum := Finset.sum_le_sum_of_subset (f := fun t => (t + 1).factorization r) hpair
  have hnot : q ∉ ({s} : Finset ℕ) := by simpa using hne
  rw [Finset.sum_insert hnot, Finset.sum_singleton] at hsum
  omega
