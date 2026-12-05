import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2.H1 := by
  intro m k hm hk
  by_contra hcon
  push_neg at hcon
  set F := m.primeFactors.filter (fun p => m < p ^ k) with hF
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hp0mem : F.min' hne ∈ F := Finset.min'_mem F hne
  have hp0m : m < (F.min' hne) ^ k := (Finset.mem_filter.mp hp0mem).2
  have hp0prime : (F.min' hne).Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp0mem).1
  have hdvd : (∏ p ∈ F, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset F m.primeFactors (fun p => p)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hle : (∏ p ∈ F, p) ≤ m := Nat.le_of_dvd hm hdvd
  have hpow : (F.min' hne) ^ F.card ≤ ∏ p ∈ F, p :=
    Finset.pow_card_le_prod F (fun p => p) (F.min' hne) (fun x hx => Finset.min'_le F x hx)
  have hk' : (F.min' hne) ^ k ≤ (F.min' hne) ^ F.card :=
    Nat.pow_le_pow_right hp0prime.pos hcon
  have hlt : m < m := lt_of_lt_of_le hp0m (le_trans hk' (le_trans hpow hle))
  exact lt_irrefl m hlt
