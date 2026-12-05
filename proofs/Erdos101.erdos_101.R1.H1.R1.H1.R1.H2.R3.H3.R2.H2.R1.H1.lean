import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2_H2_R1
import Mathlib

/-!
# Positive density of completed six-center configurations

Direct proof of Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R2.H2.R1.H1
via the triangle removal lemma on the tripartite incidence graph followed by
three finite Cauchy-Schwarz doublings.
-/

namespace OMA.Proof_Erdos101_DenseSixCenters

open EuclideanGeometry Finset SimpleGraph SimpleGraph.TripartiteFromTriangles Sum3
open scoped Classical

private lemma cs_double {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset (α × β)) (R : Finset ((α × α) × β))
    (hR : ∀ p : (α × α) × β, p ∈ R ↔ (p.1.1, p.2) ∈ S ∧ (p.1.2, p.2) ∈ S) :
    (S.card : ℝ) ^ 2 ≤ (Fintype.card β : ℝ) * (R.card : ℝ) := by
  let deg : β → ℕ := fun b => (Finset.univ.filter fun a : α => (a, b) ∈ S).card
  have hsum : S.card = ∑ b : β, deg b := by
    have h1 : S.card = (Finset.univ.filter fun p : α × β => p ∈ S).card := by
      congr 1; ext p; simp
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [deg, Finset.card_filter]
  have hReq : R = Finset.univ.filter fun p : (α × α) × β =>
      (p.1.1, p.2) ∈ S ∧ (p.1.2, p.2) ∈ S := by
    ext p; simp [hR]
  have hsq : R.card = ∑ b : β, (deg b) ^ 2 := by
    rw [hReq, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, sq]
    simp only [deg, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    by_cases h₁ : (a₁, b) ∈ S <;> by_cases h₂ : (a₂, b) ∈ S <;> simp [h₁, h₂]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β))
    (f := fun b => (deg b : ℝ))
  rw [Finset.card_univ] at hcs
  have hsumR : (S.card : ℝ) = ∑ b : β, (deg b : ℝ) := by exact_mod_cast hsum
  have hsqR : (R.card : ℝ) = ∑ b : β, (deg b : ℝ) ^ 2 := by exact_mod_cast hsq
  rw [hsumR, hsqR]
  exact hcs

private lemma triple_cs_double {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Δ : Finset (α × β × γ)) (Q : Finset ((α × α) × (β × β) × (γ × γ)))
    (hQ : ∀ q : (α × α) × (β × β) × (γ × γ), q ∈ Q ↔
      (q.1.1, q.2.1.1, q.2.2.1) ∈ Δ ∧ (q.1.1, q.2.1.1, q.2.2.2) ∈ Δ ∧
      (q.1.1, q.2.1.2, q.2.2.1) ∈ Δ ∧ (q.1.1, q.2.1.2, q.2.2.2) ∈ Δ ∧
      (q.1.2, q.2.1.1, q.2.2.1) ∈ Δ ∧ (q.1.2, q.2.1.1, q.2.2.2) ∈ Δ ∧
      (q.1.2, q.2.1.2, q.2.2.1) ∈ Δ ∧ (q.1.2, q.2.1.2, q.2.2.2) ∈ Δ)
    (n : ℕ) (c0 : ℝ) (hc0 : 0 < c0) (hn : 0 < n)
    (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n) (hγ : Fintype.card γ ≤ n)
    (hΔ : c0 * (n : ℝ) ^ 3 ≤ (Δ.card : ℝ)) :
    c0 ^ 8 * (n : ℝ) ^ 6 ≤ (Q.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hαR : (Fintype.card α : ℝ) ≤ (n : ℝ) := by exact_mod_cast hα
  have hβR : (Fintype.card β : ℝ) ≤ (n : ℝ) := by exact_mod_cast hβ
  have hγR : (Fintype.card γ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hγ
  let R1 : Finset ((α × α) × (β × γ)) :=
    Finset.univ.filter fun p => (p.1.1, p.2) ∈ Δ ∧ (p.1.2, p.2) ∈ Δ
  have hR1 : c0 ^ 2 * (n : ℝ) ^ 4 ≤ (R1.card : ℝ) := by
    have hcs := cs_double Δ R1 (fun p => by simp [R1])
    have hY : (Fintype.card (β × γ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      nlinarith
    have hsq : (c0 * (n : ℝ) ^ 3) ^ 2 ≤ (Δ.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hΔ 2
    have h1 : (Fintype.card (β × γ) : ℝ) * (R1.card : ℝ) ≤ (n : ℝ) ^ 2 * (R1.card : ℝ) :=
      mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg _)
    have hchain : c0 ^ 2 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 2 * (R1.card : ℝ) := by
      linarith [show (c0 * (n : ℝ) ^ 3) ^ 2 = c0 ^ 2 * (n : ℝ) ^ 6 by ring]
    have hpos2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  let R1' : Finset (β × ((α × α) × γ)) :=
    Finset.univ.filter fun p => (p.2.1.1, p.1, p.2.2) ∈ Δ ∧ (p.2.1.2, p.1, p.2.2) ∈ Δ
  have hR1'_eq : R1'.card = R1.card := by
    refine Finset.card_bij (fun p _ => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_
    · intro p hp; simp only [R1, R1', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨b₁, ⟨a₁, a₁'⟩, c₁⟩
      rcases p₂ with ⟨b₂, ⟨a₂, a₂'⟩, c₂⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
    · intro q hq
      rcases q with ⟨⟨a₁, a₂⟩, b, c⟩
      refine ⟨(b, (a₁, a₂), c), ?_, rfl⟩
      simp only [R1, R1', Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
  let R2 : Finset ((β × β) × ((α × α) × γ)) :=
    Finset.univ.filter fun p => (p.1.1, p.2) ∈ R1' ∧ (p.1.2, p.2) ∈ R1'
  have hR2 : c0 ^ 4 * (n : ℝ) ^ 5 ≤ (R2.card : ℝ) := by
    have hcs := cs_double R1' R2 (fun p => by simp [R2])
    have hY : (Fintype.card ((α × α) × γ) : ℝ) ≤ (n : ℝ) ^ 3 := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      have h12 : (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hαR hαR (Nat.cast_nonneg _) hn_pos.le
      have h123 : (Fintype.card α : ℝ) * (Fintype.card α : ℝ) * (Fintype.card γ : ℝ) ≤
          (n : ℝ) * (n : ℝ) * (n : ℝ) :=
        mul_le_mul h12 hγR (Nat.cast_nonneg _) (by positivity)
      linarith [show (n : ℝ) * (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 3 by ring]
    have hR1'R : c0 ^ 2 * (n : ℝ) ^ 4 ≤ (R1'.card : ℝ) := by rw [hR1'_eq]; exact hR1
    have hsq : (c0 ^ 2 * (n : ℝ) ^ 4) ^ 2 ≤ (R1'.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hR1'R 2
    have h1 : (Fintype.card ((α × α) × γ) : ℝ) * (R2.card : ℝ) ≤ (n : ℝ) ^ 3 * (R2.card : ℝ) :=
      mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg _)
    have hchain : c0 ^ 4 * (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 3 * (R2.card : ℝ) := by
      linarith [show (c0 ^ 2 * (n : ℝ) ^ 4) ^ 2 = c0 ^ 4 * (n : ℝ) ^ 8 by ring]
    have hpos3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    nlinarith
  let R2' : Finset (γ × ((α × α) × (β × β))) :=
    Finset.univ.filter fun p => (p.2.2.1, p.2.1, p.1) ∈ R1' ∧ (p.2.2.2, p.2.1, p.1) ∈ R1'
  have hR2'_eq : R2'.card = R2.card := by
    refine Finset.card_bij (fun p _ => (p.2.2, p.2.1, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [R2, R2', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨c₁, A₁, B₁⟩
      rcases p₂ with ⟨c₂, A₂, B₂⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · intro q hq
      rcases q with ⟨B, A, c⟩
      refine ⟨(c, A, B), ?_, rfl⟩
      simp only [R2, R2', Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
  let R3 : Finset ((γ × γ) × ((α × α) × (β × β))) :=
    Finset.univ.filter fun p => (p.1.1, p.2) ∈ R2' ∧ (p.1.2, p.2) ∈ R2'
  have hR3 : c0 ^ 8 * (n : ℝ) ^ 6 ≤ (R3.card : ℝ) := by
    have hcs := cs_double R2' R3 (fun p => by simp [R3])
    have hY : (Fintype.card ((α × α) × (β × β)) : ℝ) ≤ (n : ℝ) ^ 4 := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      have hA : (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hB : (Fintype.card β : ℝ) * (Fintype.card β : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hAB := mul_le_mul hA hB (by positivity) (by positivity)
      linarith [show (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 by ring]
    have hR2'R : c0 ^ 4 * (n : ℝ) ^ 5 ≤ (R2'.card : ℝ) := by rw [hR2'_eq]; exact hR2
    have hsq : (c0 ^ 4 * (n : ℝ) ^ 5) ^ 2 ≤ (R2'.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hR2'R 2
    have h1 : (Fintype.card ((α × α) × (β × β)) : ℝ) * (R3.card : ℝ) ≤
        (n : ℝ) ^ 4 * (R3.card : ℝ) :=
      mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg _)
    have hchain : c0 ^ 8 * (n : ℝ) ^ 10 ≤ (n : ℝ) ^ 4 * (R3.card : ℝ) := by
      linarith [show (c0 ^ 4 * (n : ℝ) ^ 5) ^ 2 = c0 ^ 8 * (n : ℝ) ^ 10 by ring]
    have hpos4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    nlinarith
  have hQ_eq : Q.card = R3.card := by
    refine Finset.card_bij (fun q _ => (q.2.2, q.1, q.2.1)) ?_ ?_ ?_
    · intro q hq
      rw [hQ] at hq
      simp only [R3, R2', R1', Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · intro q₁ _ q₂ _ h
      rcases q₁ with ⟨A₁, B₁, C₁⟩
      rcases q₂ with ⟨A₂, B₂, C₂⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · intro p hp
      rcases p with ⟨C, A, B⟩
      refine ⟨(A, B, C), ?_, rfl⟩
      rw [hQ]
      simp only [R3, R2', R1', Finset.mem_filter, Finset.mem_univ, true_and] at hp
      tauto
  rw [hQ_eq]
  exact hR3

private lemma card_filter_distinct_pairs {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q Qgood : Finset ((α × α) × (β × β) × (γ × γ)))
    (hQg : ∀ q, q ∈ Qgood ↔ q ∈ Q ∧ q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2)
    (n : ℕ) (hα : Fintype.card α ≤ n) (hβ : Fintype.card β ≤ n) (hγ : Fintype.card γ ≤ n) :
    Q.card ≤ Qgood.card + 3 * n ^ 5 := by
  let D1 : Finset ((α × α) × (β × β) × (γ × γ)) := Finset.univ.filter fun q => q.1.1 = q.1.2
  let D2 : Finset ((α × α) × (β × β) × (γ × γ)) := Finset.univ.filter fun q => q.2.1.1 = q.2.1.2
  let D3 : Finset ((α × α) × (β × β) × (γ × γ)) := Finset.univ.filter fun q => q.2.2.1 = q.2.2.2
  have hD1 : D1.card ≤ n ^ 5 := by
    have heq : D1.card = Fintype.card (α × (β × β) × (γ × γ)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun q _ => (q.1.1, q.2)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ hq₁ q₂ hq₂ h
        have e1 : q₁.1.1 = q₁.1.2 := (Finset.mem_filter.mp hq₁).2
        have e2 : q₂.1.1 = q₂.1.2 := (Finset.mem_filter.mp hq₂).2
        rcases q₁ with ⟨⟨a₁, a₁'⟩, r₁⟩
        rcases q₂ with ⟨⟨a₂, a₂'⟩, r₂⟩
        simp only [Prod.mk.injEq] at h e1 e2
        rcases h with ⟨rfl, rfl⟩
        subst e1; subst e2; rfl
      · intro p _
        exact ⟨((p.1, p.1), p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [heq]
    simp only [Fintype.card_prod]
    calc Fintype.card α * (Fintype.card β * Fintype.card β * (Fintype.card γ * Fintype.card γ))
        ≤ n * (n * n * (n * n)) := by gcongr
      _ = n ^ 5 := by ring
  have hD2 : D2.card ≤ n ^ 5 := by
    have heq : D2.card = Fintype.card ((α × α) × β × (γ × γ)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun q _ => (q.1, q.2.1.1, q.2.2)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ hq₁ q₂ hq₂ h
        have e1 : q₁.2.1.1 = q₁.2.1.2 := (Finset.mem_filter.mp hq₁).2
        have e2 : q₂.2.1.1 = q₂.2.1.2 := (Finset.mem_filter.mp hq₂).2
        rcases q₁ with ⟨A₁, ⟨b₁, b₁'⟩, C₁⟩
        rcases q₂ with ⟨A₂, ⟨b₂, b₂'⟩, C₂⟩
        simp only [Prod.mk.injEq] at h e1 e2
        rcases h with ⟨rfl, rfl, rfl⟩
        subst e1; subst e2; rfl
      · intro p _
        exact ⟨(p.1, (p.2.1, p.2.1), p.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [heq]
    simp only [Fintype.card_prod]
    calc Fintype.card α * Fintype.card α * (Fintype.card β * (Fintype.card γ * Fintype.card γ))
        ≤ n * n * (n * (n * n)) := by gcongr
      _ = n ^ 5 := by ring
  have hD3 : D3.card ≤ n ^ 5 := by
    have heq : D3.card = Fintype.card ((α × α) × (β × β) × γ) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun q _ => (q.1, q.2.1, q.2.2.1)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ hq₁ q₂ hq₂ h
        have e1 : q₁.2.2.1 = q₁.2.2.2 := (Finset.mem_filter.mp hq₁).2
        have e2 : q₂.2.2.1 = q₂.2.2.2 := (Finset.mem_filter.mp hq₂).2
        rcases q₁ with ⟨A₁, B₁, ⟨c₁, c₁'⟩⟩
        rcases q₂ with ⟨A₂, B₂, ⟨c₂, c₂'⟩⟩
        simp only [Prod.mk.injEq] at h e1 e2
        rcases h with ⟨rfl, rfl, rfl⟩
        subst e1; subst e2; rfl
      · intro p _
        exact ⟨(p.1, p.2.1, (p.2.2, p.2.2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [heq]
    simp only [Fintype.card_prod]
    calc Fintype.card α * Fintype.card α * (Fintype.card β * Fintype.card β * Fintype.card γ)
        ≤ n * n * (n * n * n) := by gcongr
      _ = n ^ 5 := by ring
  have hcov : Q ⊆ Qgood ∪ (D1 ∪ D2 ∪ D3) := by
    intro q hq
    by_cases h1 : q.1.1 = q.1.2
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))
    · by_cases h2 : q.2.1.1 = q.2.1.2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
      · by_cases h3 : q.2.2.1 = q.2.2.2
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
        · exact Finset.mem_union_left _ ((hQg q).mpr ⟨hq, h1, h2, h3⟩)
  calc Q.card
      ≤ (Qgood ∪ (D1 ∪ D2 ∪ D3)).card := Finset.card_le_card hcov
    _ ≤ Qgood.card + (D1 ∪ D2 ∪ D3).card := Finset.card_union_le _ _
    _ ≤ Qgood.card + ((D1 ∪ D2).card + D3.card) := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ Qgood.card + ((D1.card + D2.card) + D3.card) := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ Qgood.card + ((n ^ 5 + n ^ 5) + n ^ 5) := by gcongr
    _ = Qgood.card + 3 * n ^ 5 := by ring

private lemma line_eq_ac {a b c : ℝ²} (hc : c ∈ line[ℝ, a, b]) (hac : a ≠ c) :
    line[ℝ, a, c] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_right_mem_of_ne hc hac.symm

private lemma line_eq_bc {a b c : ℝ²} (hc : c ∈ line[ℝ, a, b]) (hbc : b ≠ c) :
    line[ℝ, b, c] = line[ℝ, a, b] := by
  have h := affineSpan_pair_eq_of_left_mem_of_ne hc hbc.symm
  rw [Set.pair_comm c b] at h
  exact h

end OMA.Proof_Erdos101_DenseSixCenters

open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2_H2_R1.H1 := by
  open EuclideanGeometry Finset SimpleGraph SimpleGraph.TripartiteFromTriangles Sum3 in
  intro η hη
  obtain ⟨δ, hδ, hδ_eq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ = SimpleGraph.triangleRemovalBound η :=
    ⟨SimpleGraph.triangleRemovalBound η, SimpleGraph.triangleRemovalBound_pos hη, rfl⟩
  obtain ⟨c0, hc0, hc0_eq⟩ : ∃ c0 : ℝ, 0 < c0 ∧ c0 = δ / 2 := ⟨δ / 2, by linarith, rfl⟩
  obtain ⟨κ, hκ, hκ_eq⟩ : ∃ κ : ℝ, 0 < κ ∧ κ = c0 ^ 8 / 2 := ⟨c0 ^ 8 / 2, by positivity, rfl⟩
  refine ⟨κ, hκ, max 1 (max ⌈2 / δ⌉₊ ⌈6 / c0 ^ 8⌉₊), ?_⟩
  intro W1 W2 W3 h12 h13 h23 n hn T hTcard hTmem hTinj
  have hn_eq : n = W1.card + W2.card + W3.card := by
    have h12_3 : Disjoint (W1 ∪ W2) W3 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
    change (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card
    rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12]
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn1
  have hW1_le : Fintype.card W1 ≤ n := by rw [Fintype.card_coe]; omega
  have hW2_le : Fintype.card W2 ≤ n := by rw [Fintype.card_coe]; omega
  have hW3_le : Fintype.card W3 ≤ n := by rw [Fintype.card_coe]; omega
  have hne12 : ∀ (a : W1) (b : W2), a.1 ≠ b.1 :=
    fun a b hab => Finset.disjoint_left.mp h12 a.2 (hab ▸ b.2)
  have hne13 : ∀ (a : W1) (c : W3), a.1 ≠ c.1 :=
    fun a c hac => Finset.disjoint_left.mp h13 a.2 (hac ▸ c.2)
  have hne23 : ∀ (b : W2) (c : W3), b.1 ≠ c.1 :=
    fun b c hbc => Finset.disjoint_left.mp h23 b.2 (hbc ▸ c.2)
  -- Lift T to an opaque Finset t : Finset (W1 × W2 × W3)
  obtain ⟨t, ht_mem⟩ : ∃ t : Finset (W1 × W2 × W3),
      ∀ p : W1 × W2 × W3, p ∈ t ↔ (p.1.1, p.2.1.1, p.2.2.1) ∈ T :=
    ⟨Finset.univ.filter fun p => (p.1.1, p.2.1.1, p.2.2.1) ∈ T, fun p => by simp⟩
  have ht_line : ∀ {a : W1} {b : W2} {c : W3}, (a, b, c) ∈ t → c.1 ∈ line[ℝ, a.1, b.1] := by
    intro a b c hp
    exact (hTmem _ ((ht_mem (a, b, c)).mp hp)).2.2.2
  have ht_card : t.card = T.card := by
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1.1, p.2.2.1)) ?_ ?_ ?_
    · intro p hp; exact (ht_mem p).mp hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁, c₁⟩
      rcases p₂ with ⟨a₂, b₂, c₂⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Prod.ext (Subtype.ext h.2.1) (Subtype.ext h.2.2))
    · intro e he
      obtain ⟨h1, h2, h3, _⟩ := hTmem e he
      refine ⟨(⟨e.1, h1⟩, ⟨e.2.1, h2⟩, ⟨e.2.2, h3⟩), ?_, rfl⟩
      exact (ht_mem _).mpr he
  -- ExplicitDisjoint for t
  have hDisj : ExplicitDisjoint t := {
    inj₀ := fun a b c a' h1 h2 => by
      have hl1 : line[ℝ, b.1, c.1] = line[ℝ, a.1, b.1] :=
        OMA.Proof_Erdos101_DenseSixCenters.line_eq_bc (ht_line h1) (hne23 b c)
      have hl2 : line[ℝ, b.1, c.1] = line[ℝ, a'.1, b.1] :=
        OMA.Proof_Erdos101_DenseSixCenters.line_eq_bc (ht_line h2) (hne23 b c)
      have heq := hTinj ((ht_mem _).mp h1) ((ht_mem _).mp h2) (hl1.symm.trans hl2)
      exact Subtype.ext (congrArg Prod.fst heq)
    inj₁ := fun a b c b' h1 h2 => by
      have hl1 : line[ℝ, a.1, c.1] = line[ℝ, a.1, b.1] :=
        OMA.Proof_Erdos101_DenseSixCenters.line_eq_ac (ht_line h1) (hne13 a c)
      have hl2 : line[ℝ, a.1, c.1] = line[ℝ, a.1, b'.1] :=
        OMA.Proof_Erdos101_DenseSixCenters.line_eq_ac (ht_line h2) (hne13 a c)
      have heq := hTinj ((ht_mem _).mp h1) ((ht_mem _).mp h2) (hl1.symm.trans hl2)
      exact Subtype.ext (congrArg (fun x => x.2.1) heq)
    inj₂ := fun a b c c' h1 h2 => by
      have heq := hTinj ((ht_mem _).mp h1) ((ht_mem _).mp h2) rfl
      exact Subtype.ext (congrArg (fun x => x.2.2) heq)
  }
  -- Apply triangle removal to the tripartite graph of t
  let G := SimpleGraph.TripartiteFromTriangles.graph t
  have hsum_card : Fintype.card W1 + Fintype.card W2 + Fintype.card W3 = n := by
    simpa [Fintype.card_coe] using hn_eq.symm
  have hfar : G.FarFromTriangleFree η := by
    apply SimpleGraph.TripartiteFromTriangles.farFromTriangleFree (t := t) (ε := η)
    rw [hsum_card, ht_card]
    simpa [Nat.cast_pow] using hTcard
  have hcliques : δ * (n : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    have h := hfar.le_card_cliqueFinset
    have hV : Fintype.card (W1 ⊕ W2 ⊕ W3) = n := by
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega
    rw [hV, ← hδ_eq] at h
    exact h
  -- Convert 3-cliques to opaque allTri : Finset (W1 × W2 × W3)
  obtain ⟨allTri, hallTri_mem⟩ : ∃ allTri : Finset (W1 × W2 × W3),
      ∀ p : W1 × W2 × W3, p ∈ allTri ↔
        G.Adj (in₀ p.1) (in₁ p.2.1) ∧ G.Adj (in₀ p.1) (in₂ p.2.2) ∧ G.Adj (in₁ p.2.1) (in₂ p.2.2) :=
    ⟨Finset.univ.filter fun p =>
      G.Adj (in₀ p.1) (in₁ p.2.1) ∧ G.Adj (in₀ p.1) (in₂ p.2.2) ∧ G.Adj (in₁ p.2.1) (in₂ p.2.2),
      fun p => by simp⟩
  have hcliques_le : (G.cliqueFinset 3).card ≤ allTri.card := by
    calc (G.cliqueFinset 3).card
        ≤ (allTri.image toTriangle).card := by
          apply Finset.card_le_card
          intro s hs
          rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
          obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
          obtain ⟨a, b, c, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
          rw [Finset.mem_image]
          refine ⟨(a, b, c), (hallTri_mem (a, b, c)).mpr ⟨hab, hac, hbc⟩, ?_⟩
          ext v
          have hv := Finset.ext_iff.mp habc v
          simpa [toTriangle_apply] using hv
      _ ≤ allTri.card := Finset.card_image_le
  -- Bound #t ≤ n^2
  have ht_le_n2 : t.card ≤ n ^ 2 := by
    have h1 : t.card ≤ (t.image fun p : W1 × W2 × W3 => (p.1, p.2.1)).card := by
      apply le_of_eq
      symm
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨a₁, b₁, c₁⟩
      rcases p₂ with ⟨a₂, b₂, c₂⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      congr 1; congr 1
      exact ExplicitDisjoint.inj₂ hp₁ hp₂
    calc t.card
        ≤ (t.image fun p : W1 × W2 × W3 => (p.1, p.2.1)).card := h1
      _ ≤ (Finset.univ : Finset (W1 × W2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card W1 * Fintype.card W2 := by simp
      _ ≤ n * n := Nat.mul_le_mul hW1_le hW2_le
      _ = n ^ 2 := (sq n).symm
  -- Opaque non-collinear triangles Δ := allTri \ t
  obtain ⟨Δ, hΔ_eq⟩ : ∃ Δ : Finset (W1 × W2 × W3), Δ = allTri \ t := ⟨allTri \ t, rfl⟩
  have hΔ_mem : ∀ p : W1 × W2 × W3, p ∈ Δ ↔ p ∈ allTri ∧ p ∉ t := by
    intro p; rw [hΔ_eq, Finset.mem_sdiff]
  have hΔ_card : c0 * (n : ℝ) ^ 3 ≤ (Δ.card : ℝ) := by
    have hsub : allTri.card ≤ Δ.card + t.card := by
      have : allTri ⊆ Δ ∪ t := fun x hx => by
        by_cases hxt : x ∈ t
        · exact Finset.mem_union_right _ hxt
        · exact Finset.mem_union_left _ ((hΔ_mem x).mpr ⟨hx, hxt⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le Δ t)
    have hsubR : (allTri.card : ℝ) ≤ (Δ.card : ℝ) + (t.card : ℝ) := by exact_mod_cast hsub
    have hcliques_leR : ((G.cliqueFinset 3).card : ℝ) ≤ (allTri.card : ℝ) := by
      exact_mod_cast hcliques_le
    have ht_leR : (t.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast ht_le_n2
    have hn_delta : 2 / δ ≤ (n : ℝ) := by
      have hceil : ⌈2 / δ⌉₊ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      exact (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast hceil)
    have h2le : (2 : ℝ) ≤ δ * (n : ℝ) := by
      have h := (div_le_iff₀ hδ).mp hn_delta
      linarith
    have h1le : (n : ℝ) ^ 2 ≤ (δ / 2) * (n : ℝ) ^ 3 := by
      have hsq_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right h2le hsq_nonneg
      have hhalf : (n : ℝ) ^ 2 ≤ (δ * (n : ℝ)) / 2 * (n : ℝ) ^ 2 := by linarith
      calc (n : ℝ) ^ 2
          ≤ (δ * (n : ℝ)) / 2 * (n : ℝ) ^ 2 := hhalf
        _ = (δ / 2) * (n : ℝ) ^ 3 := by ring
    have hmain : δ * (n : ℝ) ^ 3 ≤ (Δ.card : ℝ) + (n : ℝ) ^ 2 := by linarith
    rw [hc0_eq]
    linarith
  -- Key non-collinearity property of Δ
  have hΔ_not_col : ∀ {a : W1} {b : W2} {c : W3}, (a, b, c) ∈ Δ → c.1 ∉ line[ℝ, a.1, b.1] := by
    intro a b c hmem hcol
    obtain ⟨hall, hnot⟩ := (hΔ_mem (a, b, c)).mp hmem
    have hadj := (hallTri_mem (a, b, c)).mp hall
    obtain ⟨c', hc'⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₀₁_iff.mp hadj.1
    obtain ⟨b', hb'⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₀₂_iff.mp hadj.2.1
    have hl1 : line[ℝ, a.1, c.1] = line[ℝ, a.1, b.1] :=
      OMA.Proof_Erdos101_DenseSixCenters.line_eq_ac hcol (hne13 a c)
    have hl2 : line[ℝ, a.1, c.1] = line[ℝ, a.1, b'.1] :=
      OMA.Proof_Erdos101_DenseSixCenters.line_eq_ac (ht_line hb') (hne13 a c)
    have heq := hTinj ((ht_mem _).mp hc') ((ht_mem _).mp hb') (hl1.symm.trans hl2)
    have hcc : c' = c := Subtype.ext (congrArg (fun x => x.2.2) heq)
    exact hnot (hcc ▸ hc')
  -- Apply triple Cauchy-Schwarz doubling with opaque Q
  obtain ⟨Q, hQ_mem⟩ : ∃ Q : Finset ((W1 × W1) × (W2 × W2) × (W3 × W3)),
      ∀ q : (W1 × W1) × (W2 × W2) × (W3 × W3), q ∈ Q ↔
        (q.1.1, q.2.1.1, q.2.2.1) ∈ Δ ∧ (q.1.1, q.2.1.1, q.2.2.2) ∈ Δ ∧
        (q.1.1, q.2.1.2, q.2.2.1) ∈ Δ ∧ (q.1.1, q.2.1.2, q.2.2.2) ∈ Δ ∧
        (q.1.2, q.2.1.1, q.2.2.1) ∈ Δ ∧ (q.1.2, q.2.1.1, q.2.2.2) ∈ Δ ∧
        (q.1.2, q.2.1.2, q.2.2.1) ∈ Δ ∧ (q.1.2, q.2.1.2, q.2.2.2) ∈ Δ :=
    ⟨Finset.univ.filter fun q =>
      (q.1.1, q.2.1.1, q.2.2.1) ∈ Δ ∧ (q.1.1, q.2.1.1, q.2.2.2) ∈ Δ ∧
      (q.1.1, q.2.1.2, q.2.2.1) ∈ Δ ∧ (q.1.1, q.2.1.2, q.2.2.2) ∈ Δ ∧
      (q.1.2, q.2.1.1, q.2.2.1) ∈ Δ ∧ (q.1.2, q.2.1.1, q.2.2.2) ∈ Δ ∧
      (q.1.2, q.2.1.2, q.2.2.1) ∈ Δ ∧ (q.1.2, q.2.1.2, q.2.2.2) ∈ Δ,
      fun q => by simp⟩
  have hQ_card : c0 ^ 8 * (n : ℝ) ^ 6 ≤ (Q.card : ℝ) :=
    OMA.Proof_Erdos101_DenseSixCenters.triple_cs_double Δ Q hQ_mem
      n c0 hc0 hn_pos_nat hW1_le hW2_le hW3_le hΔ_card
  have hQ_Δ : ∀ q ∈ Q,
      ∀ a : W1, (a = q.1.1 ∨ a = q.1.2) →
      ∀ b : W2, (b = q.2.1.1 ∨ b = q.2.1.2) →
      ∀ c : W3, (c = q.2.2.1 ∨ c = q.2.2.2) → (a, b, c) ∈ Δ := by
    intro q hq a ha b hb c hc
    have h8 := (hQ_mem q).mp hq
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto
  -- Filter out degenerate pairs with opaque Qgood
  obtain ⟨Qgood, hQg_mem⟩ : ∃ Qgood : Finset ((W1 × W1) × (W2 × W2) × (W3 × W3)),
      ∀ q : (W1 × W1) × (W2 × W2) × (W3 × W3), q ∈ Qgood ↔
        q ∈ Q ∧ q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2 :=
    ⟨Q.filter fun q => q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2,
      fun q => Finset.mem_filter⟩
  have hQgood_card : κ * (n : ℝ) ^ 6 ≤ (Qgood.card : ℝ) := by
    have hcard_nat : Q.card ≤ Qgood.card + 3 * n ^ 5 :=
      OMA.Proof_Erdos101_DenseSixCenters.card_filter_distinct_pairs Q Qgood
        hQg_mem n hW1_le hW2_le hW3_le
    have hcard_R : (Q.card : ℝ) ≤ (Qgood.card : ℝ) + 3 * (n : ℝ) ^ 5 := by
      exact_mod_cast hcard_nat
    have hn_c0 : 6 / c0 ^ 8 ≤ (n : ℝ) := by
      have hceil : ⌈6 / c0 ^ 8⌉₊ ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      exact (Nat.le_ceil (6 / c0 ^ 8)).trans (by exact_mod_cast hceil)
    have hc08_pos : (0 : ℝ) < c0 ^ 8 := pow_pos hc0 8
    have h6le : (6 : ℝ) ≤ c0 ^ 8 * (n : ℝ) := by
      have h := (div_le_iff₀ hc08_pos).mp hn_c0
      linarith
    have h3le : 3 * (n : ℝ) ^ 5 ≤ (c0 ^ 8 / 2) * (n : ℝ) ^ 6 := by
      have h5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := pow_nonneg (Nat.cast_nonneg n) 5
      have hmul := mul_le_mul_of_nonneg_right h6le h5
      have hhalf : 3 * (n : ℝ) ^ 5 ≤ (c0 ^ 8 * (n : ℝ)) / 2 * (n : ℝ) ^ 5 := by linarith
      calc 3 * (n : ℝ) ^ 5
          ≤ (c0 ^ 8 * (n : ℝ)) / 2 * (n : ℝ) ^ 5 := hhalf
        _ = (c0 ^ 8 / 2) * (n : ℝ) ^ 6 := by ring
    rw [hκ_eq]
    linarith
  -- Every q ∈ Qgood satisfies all target conditions
  have hsub : Qgood ⊆ Finset.univ.filter (fun q : (W1 × W1) × (W2 × W2) × (W3 × W3) =>
      let A : Finset ℝ² := {q.1.1.val, q.1.2.val}
      let B : Finset ℝ² := {q.2.1.1.val, q.2.1.2.val}
      let C : Finset ℝ² := {q.2.2.1.val, q.2.2.2.val}
      A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
      (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
        ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
        ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
      (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
      (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
      (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z])) := by
    intro q hqg
    obtain ⟨hq, hneA, hneB, hneC⟩ := (hQg_mem q).mp hqg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set A : Finset ℝ² := {q.1.1.val, q.1.2.val}
    set B : Finset ℝ² := {q.2.1.1.val, q.2.1.2.val}
    set C : Finset ℝ² := {q.2.2.1.val, q.2.2.2.val}
    have hA_card : A.card = 2 := Finset.card_pair (fun h => hneA (Subtype.ext h))
    have hB_card : B.card = 2 := Finset.card_pair (fun h => hneB (Subtype.ext h))
    have hC_card : C.card = 2 := Finset.card_pair (fun h => hneC (Subtype.ext h))
    have hA_mem : ∀ {x : ℝ²}, x ∈ A → ∃ a : W1, a.1 = x ∧ (a = q.1.1 ∨ a = q.1.2) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨q.1.1, rfl, Or.inl rfl⟩
      · rw [Finset.mem_singleton] at hx'
        exact ⟨q.1.2, hx'.symm, Or.inr rfl⟩
    have hB_mem : ∀ {y : ℝ²}, y ∈ B → ∃ b : W2, b.1 = y ∧ (b = q.2.1.1 ∨ b = q.2.1.2) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨q.2.1.1, rfl, Or.inl rfl⟩
      · rw [Finset.mem_singleton] at hy'
        exact ⟨q.2.1.2, hy'.symm, Or.inr rfl⟩
    have hC_mem : ∀ {z : ℝ²}, z ∈ C → ∃ c : W3, c.1 = z ∧ (c = q.2.2.1 ∨ c = q.2.2.2) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨q.2.2.1, rfl, Or.inl rfl⟩
      · rw [Finset.mem_singleton] at hz'
        exact ⟨q.2.2.2, hz'.symm, Or.inr rfl⟩
    have hnc_AB : ∀ {x y z : ℝ²}, x ∈ A → y ∈ B → z ∈ C → z ∉ line[ℝ, x, y] := by
      intro x y z hx hy hz
      obtain ⟨a, rfl, ha⟩ := hA_mem hx
      obtain ⟨b, rfl, hb⟩ := hB_mem hy
      obtain ⟨c, rfl, hc⟩ := hC_mem hz
      exact hΔ_not_col (hQ_Δ q hq a ha b hb c hc)
    have hnc_AC : ∀ {x y z : ℝ²}, x ∈ A → y ∈ B → z ∈ C → y ∉ line[ℝ, x, z] := by
      intro x y z hx hy hz hmem
      obtain ⟨a, rfl, ha⟩ := hA_mem hx
      obtain ⟨b, rfl, hb⟩ := hB_mem hy
      obtain ⟨c, rfl, hc⟩ := hC_mem hz
      have hl : line[ℝ, a.1, b.1] = line[ℝ, a.1, c.1] :=
        OMA.Proof_Erdos101_DenseSixCenters.line_eq_ac hmem (hne12 a b)
      exact hΔ_not_col (hQ_Δ q hq a ha b hb c hc) (hl ▸ right_mem_affineSpan_pair ℝ a.1 c.1)
    have hnc_BC : ∀ {x y z : ℝ²}, x ∈ A → y ∈ B → z ∈ C → x ∉ line[ℝ, y, z] := by
      intro x y z hx hy hz hmem
      obtain ⟨a, rfl, ha⟩ := hA_mem hx
      obtain ⟨b, rfl, hb⟩ := hB_mem hy
      obtain ⟨c, rfl, hc⟩ := hC_mem hz
      have hl : line[ℝ, a.1, b.1] = line[ℝ, b.1, c.1] := by
        have h := affineSpan_pair_eq_of_left_mem_of_ne hmem (hne13 a c)
        have h' : line[ℝ, a.1, b.1] = line[ℝ, a.1, c.1] := by
          have hb_in : b.1 ∈ line[ℝ, a.1, c.1] := by
            rw [h]; exact left_mem_affineSpan_pair ℝ b.1 c.1
          exact OMA.Proof_Erdos101_DenseSixCenters.line_eq_ac hb_in (hne12 a b)
        exact h'.trans h
      exact hΔ_not_col (hQ_Δ q hq a ha b hb c hc) (hl ▸ right_mem_affineSpan_pair ℝ b.1 c.1)
    have hw_AB : ∀ {x y : ℝ²}, x ∈ A → y ∈ B →
        ∃ z : W3, (x, y, z.1) ∈ T ∧ z.1 ∈ line[ℝ, x, y] := by
      intro x y hx hy
      obtain ⟨a, rfl, ha⟩ := hA_mem hx
      obtain ⟨b, rfl, hb⟩ := hB_mem hy
      have hmemΔ := hQ_Δ q hq a ha b hb q.2.2.1 (Or.inl rfl)
      have hadj := ((hallTri_mem _).mp ((hΔ_mem _).mp hmemΔ).1).1
      obtain ⟨z, hz⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₀₁_iff.mp hadj
      exact ⟨z, (ht_mem _).mp hz, ht_line hz⟩
    have hw_AC : ∀ {x z : ℝ²}, x ∈ A → z ∈ C →
        ∃ y : W2, (x, y.1, z) ∈ T ∧ line[ℝ, x, y.1] = line[ℝ, x, z] ∧ y.1 ∈ line[ℝ, x, z] := by
      intro x z hx hz
      obtain ⟨a, rfl, ha⟩ := hA_mem hx
      obtain ⟨c, rfl, hc⟩ := hC_mem hz
      have hmemΔ := hQ_Δ q hq a ha q.2.1.1 (Or.inl rfl) c hc
      have hadj := ((hallTri_mem _).mp ((hΔ_mem _).mp hmemΔ).1).2.1
      obtain ⟨y, hy⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₀₂_iff.mp hadj
      have hl : line[ℝ, a.1, c.1] = line[ℝ, a.1, y.1] :=
        OMA.Proof_Erdos101_DenseSixCenters.line_eq_ac (ht_line hy) (hne13 a c)
      exact ⟨y, (ht_mem _).mp hy, hl.symm, hl ▸ right_mem_affineSpan_pair ℝ a.1 y.1⟩
    have hw_BC : ∀ {y z : ℝ²}, y ∈ B → z ∈ C →
        ∃ x : W1, (x.1, y, z) ∈ T ∧ line[ℝ, x.1, y] = line[ℝ, y, z] ∧ x.1 ∈ line[ℝ, y, z] := by
      intro y z hy hz
      obtain ⟨b, rfl, hb⟩ := hB_mem hy
      obtain ⟨c, rfl, hc⟩ := hC_mem hz
      have hmemΔ := hQ_Δ q hq q.1.1 (Or.inl rfl) b hb c hc
      have hadj := ((hallTri_mem _).mp ((hΔ_mem _).mp hmemΔ).1).2.2
      obtain ⟨x, hx⟩ := SimpleGraph.TripartiteFromTriangles.Graph.in₁₂_iff.mp hadj
      have hl : line[ℝ, b.1, c.1] = line[ℝ, x.1, b.1] :=
        OMA.Proof_Erdos101_DenseSixCenters.line_eq_bc (ht_line hx) (hne23 b c)
      exact ⟨x, (ht_mem _).mp hx, hl.symm, hl ▸ left_mem_affineSpan_pair ℝ x.1 b.1⟩
    let LAB := (A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])
    let LAC := (A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])
    let LBC := (B ×ˢ C).image (fun e => line[ℝ, e.1, e.2])
    have hLAB_card : LAB.card = 4 := by
      have hinj : Set.InjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) (A ×ˢ B : Finset (ℝ² × ℝ²)) := by
        intro p₁ hp₁ p₂ hp₂ hline
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        obtain ⟨z₁, hz₁, _⟩ := hw_AB hp₁.1 hp₁.2
        obtain ⟨z₂, hz₂, _⟩ := hw_AB hp₂.1 hp₂.2
        have heq := hTinj hz₁ hz₂ hline
        exact Prod.ext (congrArg (fun u => u.1) heq) (congrArg (fun u => u.2.1) heq)
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, hA_card, hB_card]
    have hLAC_card : LAC.card = 4 := by
      have hinj : Set.InjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) (A ×ˢ C : Finset (ℝ² × ℝ²)) := by
        intro p₁ hp₁ p₂ hp₂ hline
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        obtain ⟨y₁, hy₁, hl₁, _⟩ := hw_AC hp₁.1 hp₁.2
        obtain ⟨y₂, hy₂, hl₂, _⟩ := hw_AC hp₂.1 hp₂.2
        have heq := hTinj hy₁ hy₂ (hl₁.trans (hline.trans hl₂.symm))
        exact Prod.ext (congrArg (fun u => u.1) heq) (congrArg (fun u => u.2.2) heq)
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, hA_card, hC_card]
    have hLBC_card : LBC.card = 4 := by
      have hinj : Set.InjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) (B ×ˢ C : Finset (ℝ² × ℝ²)) := by
        intro p₁ hp₁ p₂ hp₂ hline
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        obtain ⟨x₁, hx₁, hl₁, _⟩ := hw_BC hp₁.1 hp₁.2
        obtain ⟨x₂, hx₂, hl₂, _⟩ := hw_BC hp₂.1 hp₂.2
        have heq := hTinj hx₁ hx₂ (hl₁.trans (hline.trans hl₂.symm))
        exact Prod.ext (congrArg (fun u => u.2.1) heq) (congrArg (fun u => u.2.2) heq)
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, hB_card, hC_card]
    have hdisj_AB_AC : Disjoint LAB LAC := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      rcases Finset.mem_image.mp hl1 with ⟨⟨x, y⟩, hxy, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨⟨x', z⟩, hx'z, hline⟩
      rw [Finset.mem_product] at hxy hx'z
      have hz_in : z ∈ line[ℝ, x, y] := hline ▸ right_mem_affineSpan_pair ℝ x' z
      exact hnc_AB hxy.1 hxy.2 hx'z.2 hz_in
    have hdisj_AB_BC : Disjoint LAB LBC := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      rcases Finset.mem_image.mp hl1 with ⟨⟨x, y⟩, hxy, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨⟨y', z⟩, hy'z, hline⟩
      rw [Finset.mem_product] at hxy hy'z
      have hz_in : z ∈ line[ℝ, x, y] := hline ▸ right_mem_affineSpan_pair ℝ y' z
      exact hnc_AB hxy.1 hxy.2 hy'z.2 hz_in
    have hdisj_AC_BC : Disjoint LAC LBC := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      rcases Finset.mem_image.mp hl1 with ⟨⟨x, z⟩, hxz, rfl⟩
      rcases Finset.mem_image.mp hl2 with ⟨⟨y, z'⟩, hyz', hline⟩
      rw [Finset.mem_product] at hxz hyz'
      have hy_in : y ∈ line[ℝ, x, z] := hline ▸ left_mem_affineSpan_pair ℝ y z'
      exact hnc_AC hxz.1 hyz'.1 hxz.2 hy_in
    have h12_lines : (LAB ∪ LAC ∪ LBC).card = 12 := by
      have hdisj_u : Disjoint (LAB ∪ LAC) LBC :=
        Finset.disjoint_union_left.mpr ⟨hdisj_AB_BC, hdisj_AC_BC⟩
      rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_AB_AC,
        hLAB_card, hLAC_card, hLBC_card]
    refine ⟨hA_card, hB_card, hC_card, h12_lines, ?_, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨z, _, hz_line⟩ := hw_AB hx hy
      refine ⟨z.1, z.2, ?_, hz_line⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with hAB | hC
      · rcases Finset.mem_union.mp hAB with hA | hB
        · obtain ⟨a, ha, _⟩ := hA_mem hA
          exact hne13 a z ha
        · obtain ⟨b, hb, _⟩ := hB_mem hB
          exact hne23 b z hb
      · exact hnc_AB hx hy hC hz_line
    · intro x hx z hz
      obtain ⟨y, _, _, hy_line⟩ := hw_AC hx hz
      refine ⟨y.1, y.2, ?_, hy_line⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with hAB | hC
      · rcases Finset.mem_union.mp hAB with hA | hB
        · obtain ⟨a, ha, _⟩ := hA_mem hA
          exact hne12 a y ha
        · exact hnc_AC hx hB hz hy_line
      · obtain ⟨c, hc, _⟩ := hC_mem hC
        exact hne23 y c hc.symm
    · intro y hy z hz
      obtain ⟨x, _, _, hx_line⟩ := hw_BC hy hz
      refine ⟨x.1, x.2, ?_, hx_line⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with hAB | hC
      · rcases Finset.mem_union.mp hAB with hA | hB
        · exact hnc_BC hA hy hz hx_line
        · obtain ⟨b, hb, _⟩ := hB_mem hB
          exact hne12 x b hb.symm
      · obtain ⟨c, hc, _⟩ := hC_mem hC
        exact hne13 x c hc.symm
  exact hQgood_card.trans (by exact_mod_cast Finset.card_le_card hsub)
