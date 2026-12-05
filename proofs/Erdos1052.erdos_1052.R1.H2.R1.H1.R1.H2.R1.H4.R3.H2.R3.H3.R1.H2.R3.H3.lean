import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3.H3 := by
  intro n hn p k hp heq
  subst heq
  have hsub : Erdos1052.properUnitaryDivisors (p ^ k) ⊆ {1} := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdlt⟩ := Finset.mem_Ico.mp hd'.1
    obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd'.2.1
    by_cases hj0 : j = 0
    · subst hj0; simp
    · exfalso
      have hjlt : j < k := by
        rcases eq_or_lt_of_le hjle with rfl | hlt
        · exact absurd hdlt (lt_irrefl _)
        · exact hlt
      have hdiv : p ^ k / p ^ j = p ^ (k - j) := Nat.pow_div hjle hp.pos
      have hcop := hd'.2.2
      rw [hdiv] at hcop
      have hp1 : p ∣ p ^ j := dvd_pow_self p hj0
      have hp2 : p ∣ p ^ (k - j) := dvd_pow_self p (by omega)
      have hpgcd : p ∣ Nat.gcd (p ^ j) (p ^ (k - j)) := Nat.dvd_gcd hp1 hp2
      rw [hcop.gcd_eq_one] at hpgcd
      exact hp.not_dvd_one hpgcd
  have hle : ∑ d ∈ Erdos1052.properUnitaryDivisors (p ^ k), d ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
    Finset.sum_le_sum_of_subset hsub
  simp only [Finset.sum_singleton] at hle
  have hsum := hn.1
  have hpk1 : p ^ k = 1 := by have := hn.2; omega
  have h1 : Erdos1052.IsUnitaryPerfect 1 := by rwa [hpk1] at hn
  simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at h1
