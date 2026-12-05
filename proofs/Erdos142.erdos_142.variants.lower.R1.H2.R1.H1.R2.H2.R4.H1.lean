import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R4
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4.H1
  intro k N S hk hS hAP
  classical
  set M := N + k - 1 with hM
  let F : ℕ → Finset ℕ := fun b => S.filter (fun x => b ≤ x + k - 1 ∧ x + k - 1 < b + k)
  have hwin : ∀ b, (F b).card ≤ k - 1 := by
    intro b
    by_contra hc
    push_neg at hc
    have hsub : F b ⊆ Finset.Icc (b + 1 - k) b := by
      intro x hx
      simp only [F, Finset.mem_filter] at hx
      have := Finset.mem_Icc.mp (hS hx.1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcardI : (Finset.Icc (b + 1 - k) b).card = b + 1 - (b + 1 - k) := Nat.card_Icc _ _
    have hle := Finset.card_le_card hsub
    have heq : F b = Finset.Icc (b + 1 - k) b :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    apply hAP
    refine ⟨b + 1 - k, 1, one_pos, fun i hi => ?_⟩
    have hmem : b + 1 - k + i * 1 ∈ F b := by
      rw [heq]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (Finset.mem_filter.mp hmem).1
  have hdc : ∑ b ∈ Finset.Icc 1 M, (F b).card = k * S.card := by
    have h1 : ∑ b ∈ Finset.Icc 1 M, (F b).card = ∑ x ∈ S,
        ((Finset.Icc 1 M).filter (fun b => b ≤ x + k - 1 ∧ x + k - 1 < b + k)).card := by
      simp only [F, Finset.card_filter]
      first | exact Finset.sum_comm | rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ x ∈ S, ((Finset.Icc 1 M).filter
        (fun b => b ≤ x + k - 1 ∧ x + k - 1 < b + k)).card = k := by
      intro x hx
      have hx' := Finset.mem_Icc.mp (hS hx)
      have he : (Finset.Icc 1 M).filter (fun b => b ≤ x + k - 1 ∧ x + k - 1 < b + k)
          = Finset.Icc x (x + k - 1) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [he, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  calc k * S.card = ∑ b ∈ Finset.Icc 1 M, (F b).card := hdc.symm
    _ ≤ ∑ b ∈ Finset.Icc 1 M, (k - 1) := Finset.sum_le_sum (fun b _ => hwin b)
    _ = (k - 1) * M := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, mul_comm]

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R4_H1.leaf

