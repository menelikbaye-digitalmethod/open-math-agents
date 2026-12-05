import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1.R2.H2.R2
-- Credit: @muhuuh
-- Keep the shifts t with X ≤ 2K(t+1). The dropped shifts satisfy t < X/(2K), so at most X/(2K) of
-- them are lost, and 2K·|A| ≥ 2X − X = X. On a kept shift, 2K·p² ≤ M·X ≤ 2K·M(t+1) gives
-- p² ≤ M(t+1) ≤ 2(M(t+1) − 1), since M(t+1) ≥ 2.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2.H1 := by
  intro K M X hK hM A₀ _ hcard
  classical
  refine ⟨A₀.filter (fun t => X ≤ 2 * K * (t + 1)), Finset.filter_subset _ _, ?_, ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := A₀) (fun t => X ≤ 2 * K * (t + 1))
    have hsub : A₀.filter (fun t => ¬ X ≤ 2 * K * (t + 1)) ⊆ Finset.range (X / (2 * K)) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_range]
      have h1 : (t + 1) * (2 * K) ≤ X := by
        have := ht.2
        rw [Nat.mul_comm]
        omega
      have h2 : t + 1 ≤ X / (2 * K) := (Nat.le_div_iff_mul_le (by omega)).mpr h1
      omega
    have hdn := Finset.card_le_card hsub
    rw [Finset.card_range] at hdn
    have hnX : 2 * K * (X / (2 * K)) ≤ X := Nat.mul_div_le X (2 * K)
    have hdK := Nat.mul_le_mul_left (2 * K) hdn
    rw [← hsplit] at hcard
    nlinarith [hcard, hdK, hnX]
  · intro t ht p hp
    rw [Finset.mem_filter] at ht
    have h1 : 2 * K * p ^ 2 ≤ 2 * K * (M * (t + 1)) := by
      calc 2 * K * p ^ 2 ≤ M * X := hp
        _ ≤ M * (2 * K * (t + 1)) := Nat.mul_le_mul_left _ ht.2
        _ = 2 * K * (M * (t + 1)) := by ring
    have h2 : p ^ 2 ≤ M * (t + 1) := Nat.le_of_mul_le_mul_left h1 (by omega)
    have h3 : 2 ≤ M * (t + 1) :=
      le_trans hM (Nat.le_mul_of_pos_right M (by omega))
    generalize p ^ 2 = P at h2 ⊢
    generalize M * (t + 1) = Y at h2 h3 ⊢
    omega
