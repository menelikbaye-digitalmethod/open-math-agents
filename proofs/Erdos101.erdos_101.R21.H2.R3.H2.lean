import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3

/-! Proof of Erdos101.erdos_101.R21.H2.R3.H2 via fiber-splitting double counting. -/

namespace OMA.P_Erdos101_erdos_101_R21_H2_R3_H2

open EuclideanGeometry
open scoped Classical

theorem h2_93009 :
    ∀ (S : Finset ℝ²) (t d : ℝ), 0 < t → 0 < d →
      (((S ×ˢ S).filter (fun e =>
          t * (S.card : ℝ) ≤ ((S.filter (fun b =>
            e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
            line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, e.1, b] ≠ line[ℝ, b, e.2])).card : ℝ))).card : ℝ) ≤ d * (S.card : ℝ) ^ 2 →
      (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, c', b1, b2, b3) := q
        a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
        line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
        line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
        line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) ≤ (t + d) * (S.card : ℝ) ^ 5 := by
  intro S t d ht hd hbig
  let F : ℝ² × ℝ² → Finset ℝ² := fun e => S.filter (fun b =>
    e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
    line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, e.1, b] ≠ line[ℝ, b, e.2])
  let Big : Finset (ℝ² × ℝ²) := (S ×ˢ S).filter (fun e => t * (S.card : ℝ) ≤ ((F e).card : ℝ))
  let Small : Finset (ℝ² × ℝ²) := (S ×ˢ S).filter (fun e => ¬ t * (S.card : ℝ) ≤ ((F e).card : ℝ))
  let Q := (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
    let (a, c', b1, b2, b3) := q
    a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
    a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
    line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
    line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
    line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b3] ≠ line[ℝ, b3, c'])
  change (Big.card : ℝ) ≤ d * (S.card : ℝ) ^ 2 at hbig
  change (Q.card : ℝ) ≤ (t + d) * (S.card : ℝ) ^ 5
  have hQ_sum : Q.card = ∑ e ∈ S ×ˢ S, (Q.filter (fun q => (q.1, q.2.1) = e)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun q hq => ?_
    have hmem := (Finset.mem_filter.mp hq).1
    simp only [Finset.mem_product] at hmem
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hmem.1, hmem.2.1⟩)
  have hfiber_le : ∀ e ∈ S ×ˢ S,
      (Q.filter (fun q => (q.1, q.2.1) = e)).card ≤ (F e).card * S.card * S.card := by
    intro e _
    let proj : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² → ℝ² × ℝ² × ℝ² := fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2)
    have hinj : Set.InjOn proj (Q.filter (fun q => (q.1, q.2.1) = e) : Set _) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have he₁ : (q₁.1, q₁.2.1) = e := (Finset.mem_filter.mp hq₁).2
      have he₂ : (q₂.1, q₂.2.1) = e := (Finset.mem_filter.mp hq₂).2
      have h12 : (q₁.1, q₁.2.1) = (q₂.1, q₂.2.1) := he₁.trans he₂.symm
      rcases q₁ with ⟨a₁, c₁, b₁₁, b₁₂, b₁₃⟩
      rcases q₂ with ⟨a₂, c₂, b₂₁, b₂₂, b₂₃⟩
      dsimp only [proj] at heq
      simp only [Prod.mk.injEq] at h12 heq
      rcases h12 with ⟨rfl, rfl⟩
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl
    have hsub : (Q.filter (fun q => (q.1, q.2.1) = e)).image proj ⊆ F e ×ˢ (S ×ˢ S) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hqQ, hqe⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqmem, hqpred⟩ := Finset.mem_filter.mp hqQ
      rcases q with ⟨a, c', b1, b2, b3⟩
      rcases e with ⟨ea, ec⟩
      simp only [Prod.mk.injEq] at hqe
      rcases hqe with ⟨rfl, rfl⟩
      simp only [Finset.mem_product] at hqmem ⊢
      refine ⟨Finset.mem_filter.mpr ⟨hqmem.2.2.1, ?_⟩, hqmem.2.2.2.1, hqmem.2.2.2.2⟩
      exact ⟨hqpred.1, hqpred.2.2.2.2.1, hqpred.2.2.2.2.2.1,
        hqpred.2.2.2.2.2.2.2.2.2.2.1, hqpred.2.2.2.2.2.2.2.2.2.2.2.1,
        hqpred.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    calc (Q.filter (fun q => (q.1, q.2.1) = e)).card
        = ((Q.filter (fun q => (q.1, q.2.1) = e)).image proj).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (F e ×ˢ (S ×ˢ S)).card := Finset.card_le_card hsub
      _ = (F e).card * S.card * S.card := by simp [Finset.card_product, mul_assoc]
  have hQ_le_nat : Q.card ≤ ∑ e ∈ S ×ˢ S, (F e).card * S.card * S.card := by
    rw [hQ_sum]
    exact Finset.sum_le_sum hfiber_le
  have hQ_le : (Q.card : ℝ) ≤ ∑ e ∈ S ×ˢ S, ((F e).card : ℝ) * (S.card : ℝ) ^ 2 := by
    have hR : (Q.card : ℝ) ≤ ((∑ e ∈ S ×ˢ S, (F e).card * S.card * S.card : ℕ) : ℝ) := by
      exact_mod_cast hQ_le_nat
    push_cast at hR
    calc (Q.card : ℝ) ≤ ∑ e ∈ S ×ˢ S, ((F e).card : ℝ) * (S.card : ℝ) * (S.card : ℝ) := hR
      _ = ∑ e ∈ S ×ˢ S, ((F e).card : ℝ) * (S.card : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (S ×ˢ S)
    (fun e => t * (S.card : ℝ) ≤ ((F e).card : ℝ))
    (fun e => ((F e).card : ℝ) * (S.card : ℝ) ^ 2)
  have hbig_sum : ∑ e ∈ Big, ((F e).card : ℝ) * (S.card : ℝ) ^ 2 ≤ d * (S.card : ℝ) ^ 5 := by
    calc ∑ e ∈ Big, ((F e).card : ℝ) * (S.card : ℝ) ^ 2
        ≤ ∑ _e ∈ Big, (S.card : ℝ) * (S.card : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hle : ((F e).card : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (Big.card : ℝ) * (S.card : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (d * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = d * (S.card : ℝ) ^ 5 := by ring
  have hsmall_sum : ∑ e ∈ Small, ((F e).card : ℝ) * (S.card : ℝ) ^ 2 ≤ t * (S.card : ℝ) ^ 5 := by
    have hsm_card : (Small.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have h1 : Small.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product] at h1
      have hR : (Small.card : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hR
      nlinarith
    calc ∑ e ∈ Small, ((F e).card : ℝ) * (S.card : ℝ) ^ 2
        ≤ ∑ _e ∈ Small, (t * (S.card : ℝ)) * (S.card : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun e he => ?_
            have hlt : ((F e).card : ℝ) < t * (S.card : ℝ) :=
              not_le.mp (Finset.mem_filter.mp he).2
            exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
      _ = (Small.card : ℝ) * (t * (S.card : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (S.card : ℝ) ^ 2 * (t * (S.card : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hsm_card (by positivity)
      _ = t * (S.card : ℝ) ^ 5 := by ring
  change (∑ e ∈ Big, ((F e).card : ℝ) * (S.card : ℝ) ^ 2) +
    (∑ e ∈ Small, ((F e).card : ℝ) * (S.card : ℝ) ^ 2) =
    ∑ e ∈ S ×ˢ S, ((F e).card : ℝ) * (S.card : ℝ) ^ 2 at hsplit
  linarith


end OMA.P_Erdos101_erdos_101_R21_H2_R3_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R3.H2 :=
  OMA.P_Erdos101_erdos_101_R21_H2_R3_H2.h2_93009
