import OMAReductions.R_Erdos101_erdos_101_R16_H2_R1

namespace OMA.P_Erdos101_erdos_101_R16_H2_R1_H1

open EuclideanGeometry
open scoped Classical BigOperators

private theorem h1_84405 :
    ∀ α β : ℝ, 0 < α → 0 < β → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
      ∀ (S H : Finset ℝ²), N ≤ S.card → H ⊆ S → β * (S.card : ℝ) ≤ (H.card : ℝ) →
        ∀ adj : ℝ² → Finset ℝ²,
          (∀ b ∈ H, adj b ⊆ S ∧ α * (S.card : ℝ) ≤ ((adj b).card : ℝ)) →
          ρ * (S.card : ℝ) ^ 2 ≤
            (((H ×ˢ H).filter (fun p : ℝ² × ℝ² =>
              p.1 ≠ p.2 ∧ ρ * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))).card : ℝ) := by
  intro α β hα hβ
  set ρ : ℝ := (α * β) ^ 2 / 4 with hρ_def
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨ρ, hρ_pos, Nat.ceil (4 / (α * β) ^ 2) + 2, ?_⟩
  intro S H hSN hHS hHcard adj hadj
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hSbig : 4 / (α * β) ^ 2 ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (4 / (α * β) ^ 2) ≤ S.card by omega))
  have h4le : 4 ≤ (α * β) ^ 2 * (S.card : ℝ) := by
    have := (div_le_iff₀ (show (0 : ℝ) < (α * β) ^ 2 by positivity)).mp hSbig; linarith
  let cdeg : ℝ² → ℕ := fun x => (H.filter (fun b => x ∈ adj b)).card
  have hsum_cdeg : ∑ x ∈ S, (cdeg x : ℝ) = ∑ b ∈ H, ((adj b).card : ℝ) := by
    have hnat : ∑ x ∈ S, cdeg x = ∑ b ∈ H, (adj b).card := by
      have h1 : ∀ x ∈ S, cdeg x = ∑ b ∈ H, if x ∈ adj b then 1 else 0 := fun x _ => by
        simp only [cdeg, Finset.card_filter]
      have h2 : ∀ b ∈ H, (adj b).card = ∑ x ∈ S, if x ∈ adj b then 1 else 0 := fun b hb => by
        rw [← Finset.card_filter]
        congr 1; ext x; simp only [Finset.mem_filter]
        exact ⟨fun hx => ⟨(hadj b hb).1 hx, hx⟩, fun hx => hx.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
    exact_mod_cast hnat
  have hC_ge : α * β * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, (cdeg x : ℝ) := by
    rw [hsum_cdeg]
    calc α * β * (S.card : ℝ) ^ 2
        = (β * (S.card : ℝ)) * (α * (S.card : ℝ)) := by ring
      _ ≤ (H.card : ℝ) * (α * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hHcard (by positivity)
      _ = ∑ _b ∈ H, (α * (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ H, ((adj b).card : ℝ) := Finset.sum_le_sum fun b hb => (hadj b hb).2
  have hsum_sq : ∑ p ∈ H ×ˢ H, ((adj p.1 ∩ adj p.2).card : ℝ) = ∑ x ∈ S, ((cdeg x : ℝ) ^ 2) := by
    have hnat : ∑ p ∈ H ×ˢ H, (adj p.1 ∩ adj p.2).card = ∑ x ∈ S, cdeg x ^ 2 := by
      have hL : ∀ p ∈ H ×ˢ H, (adj p.1 ∩ adj p.2).card =
          ∑ x ∈ S, if (x ∈ adj p.1 ∧ x ∈ adj p.2) then 1 else 0 := by
        intro p hp
        have hp1 := (Finset.mem_product.mp hp).1
        rw [← Finset.card_filter]
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(hadj p.1 hp1).1 h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]
      have heq : (H ×ˢ H).filter (fun p => x ∈ adj p.1 ∧ x ∈ adj p.2) =
          (H.filter (fun b => x ∈ adj b)) ×ˢ (H.filter (fun b => x ∈ adj b)) := by
        ext ⟨b1, b2⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
      rw [heq, Finset.card_product, sq]
    exact_mod_cast hnat
  have hCS : (∑ x ∈ S, (cdeg x : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ((cdeg x : ℝ) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => (cdeg x : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have htot_ge : (α * β) ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ H ×ˢ H, ((adj p.1 ∩ adj p.2).card : ℝ) := by
    rw [hsum_sq]
    have hsq : ((α * β) * (S.card : ℝ) ^ 2) ^ 2 ≤ (∑ x ∈ S, (cdeg x : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hC_ge 2
    nlinarith
  let Good := (H ×ˢ H).filter (fun p : ℝ² × ℝ² =>
    p.1 ≠ p.2 ∧ ρ * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))
  let Diag := (H ×ˢ H).filter (fun p : ℝ² × ℝ² => p.1 = p.2)
  let Light := (H ×ˢ H).filter (fun p : ℝ² × ℝ² =>
    p.1 ≠ p.2 ∧ ((adj p.1 ∩ adj p.2).card : ℝ) < ρ * (S.card : ℝ))
  have hpart : ∀ p ∈ H ×ˢ H,
      ((adj p.1 ∩ adj p.2).card : ℝ) ≤
      (if p ∈ Good then (S.card : ℝ) else 0) +
      (if p ∈ Diag then (S.card : ℝ) else 0) +
      (if p ∈ Light then ρ * (S.card : ℝ) else 0) := by
    intro p hp
    have hleS : ((adj p.1 ∩ adj p.2).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hadj p.1 (Finset.mem_product.mp hp).1).1)
    by_cases heq : p.1 = p.2
    · have hpD : p ∈ Diag := Finset.mem_filter.mpr ⟨hp, heq⟩
      have hpG : p ∉ Good := fun h => (Finset.mem_filter.mp h).2.1 heq
      have hpL : p ∉ Light := fun h => (Finset.mem_filter.mp h).2.1 heq
      simp only [hpD, hpG, hpL, ↓reduceIte, zero_add, add_zero]; exact hleS
    · by_cases hhv : ρ * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ)
      · have hpG : p ∈ Good := Finset.mem_filter.mpr ⟨hp, heq, hhv⟩
        have hpD : p ∉ Diag := fun h => heq (Finset.mem_filter.mp h).2
        have hpL : p ∉ Light := fun h => by linarith [(Finset.mem_filter.mp h).2.2]
        simp only [hpG, hpD, hpL, ↓reduceIte, add_zero]; exact hleS
      · have hlt : ((adj p.1 ∩ adj p.2).card : ℝ) < ρ * (S.card : ℝ) := lt_of_not_ge hhv
        have hpL : p ∈ Light := Finset.mem_filter.mpr ⟨hp, heq, hlt⟩
        have hpG : p ∉ Good := fun h => by linarith [(Finset.mem_filter.mp h).2.2]
        have hpD : p ∉ Diag := fun h => heq (Finset.mem_filter.mp h).2
        simp only [hpL, hpG, hpD, ↓reduceIte, zero_add]; exact hlt.le
  have hDiag_card : Diag.card ≤ S.card := by
    have hsub : Diag ⊆ H.image (fun b => (b, b)) := by
      intro ⟨b1, b2⟩ hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_product.mp h1.1
      have heq : b1 = b2 := h1.2
      subst heq
      exact Finset.mem_image.mpr ⟨b1, h2.1, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_le_card hHS))
  have hLight_card : Light.card ≤ S.card * S.card := by
    have h1 : Light.card ≤ (H ×ˢ H).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at h1
    exact h1.trans (Nat.mul_le_mul (Finset.card_le_card hHS) (Finset.card_le_card hHS))
  have hsum_ub : ∑ p ∈ H ×ˢ H, ((adj p.1 ∩ adj p.2).card : ℝ) ≤
      (Good.card : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 + ρ * (S.card : ℝ) ^ 3 := by
    calc ∑ p ∈ H ×ˢ H, ((adj p.1 ∩ adj p.2).card : ℝ)
        ≤ ∑ p ∈ H ×ˢ H, ((if p ∈ Good then (S.card : ℝ) else 0) +
            (if p ∈ Diag then (S.card : ℝ) else 0) +
            (if p ∈ Light then ρ * (S.card : ℝ) else 0)) := Finset.sum_le_sum hpart
      _ = (∑ p ∈ H ×ˢ H, if p ∈ Good then (S.card : ℝ) else 0) +
          (∑ p ∈ H ×ˢ H, if p ∈ Diag then (S.card : ℝ) else 0) +
          (∑ p ∈ H ×ˢ H, if p ∈ Light then ρ * (S.card : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (Good.card : ℝ) * (S.card : ℝ) + (Diag.card : ℝ) * (S.card : ℝ) +
          (Light.card : ℝ) * (ρ * (S.card : ℝ)) := by
          have hG : (H ×ˢ H).filter (· ∈ Good) = Good :=
            Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
          have hD : (H ×ˢ H).filter (· ∈ Diag) = Diag :=
            Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
          have hL : (H ×ˢ H).filter (· ∈ Light) = Light :=
            Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
          simp only [← Finset.sum_filter, hG, hD, hL, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Good.card : ℝ) * (S.card : ℝ) + (S.card : ℝ) ^ 2 + ρ * (S.card : ℝ) ^ 3 := by
          have hD' : (Diag.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hDiag_card
          have hL' : (Light.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
            have : (Light.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hLight_card
            linarith
          have hDmul : (Diag.card : ℝ) * (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
          have hLmul : (Light.card : ℝ) * (ρ * (S.card : ℝ)) ≤ (S.card : ℝ) ^ 2 * (ρ * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hL' (by positivity)
          linarith
  have hS2_le : (S.card : ℝ) ^ 2 ≤ ρ * (S.card : ℝ) ^ 3 := by
    rw [hρ_def]
    have h1 : 4 * (S.card : ℝ) ^ 2 ≤ (α * β) ^ 2 * (S.card : ℝ) ^ 3 := by
      have : 0 ≤ (S.card : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have hGood_S : ρ * (S.card : ℝ) ^ 3 ≤ (Good.card : ℝ) * (S.card : ℝ) := by
    rw [hρ_def] at hsum_ub hS2_le ⊢
    nlinarith
  nlinarith

end OMA.P_Erdos101_erdos_101_R16_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R1.H1 :=
  OMA.P_Erdos101_erdos_101_R16_H2_R1_H1.h1_84405
