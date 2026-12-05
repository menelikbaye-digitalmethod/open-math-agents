import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1.H1 := by
  intro c
  let D := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hD0 : D ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  refine ⟨D.primeFactors.card, fun A => ⟨0, fun n _hn => ?_⟩⟩
  dsimp only
  intro _hP4 _U _hU _hc _hpre _hne _hB _hmR
  have hsub : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => p ≤ A ∧ p ∣ D) ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hpP, _, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpf, _, _⟩ := Finset.mem_filter.mp hpP
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpf, hpD, hD0⟩
  exact Finset.card_le_card hsub
