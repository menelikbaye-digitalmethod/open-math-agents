import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R4
-- Credit: @perturbedmuffin
-- Minimum degree pruning: a least subfamily A' with |A| <= |A'| + delta n #(points of S on no line of A').
-- Removing the lines through a light point loses fewer than delta n lines and frees that point for good.

namespace RelPrune

/-- Minimum degree pruning for an incidence relation. There is a subfamily T₂ of T₁ such that every label v
of W incident to some member of T₂ is incident to at least θ of them, and at most θ |W| members are lost:
take a subfamily of least cardinality among those with |T₁| ≤ |T| + θ #(labels of W incident to nothing in T). -/
theorem prune_rel {α V : Type*} [DecidableEq α] [DecidableEq V] (R : α → V → Prop)
    (W : Finset V) (θ : ℝ) (hθ : 0 ≤ θ) (T₁ : Finset α) :
    ∃ T₂ ⊆ T₁, (T₁.card : ℝ) ≤ (T₂.card : ℝ) + θ * (W.card : ℝ) ∧
      ∀ v ∈ W, (∃ a ∈ T₂, R a v) →
        ∀ F : Finset α, (∀ a, a ∈ F ↔ a ∈ T₂ ∧ R a v) → θ ≤ (F.card : ℝ) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset α → Finset V,
      ∀ T v, v ∈ D T ↔ v ∈ W ∧ ∀ a ∈ T, ¬ R a v :=
    ⟨fun T => W.filter (fun v => ∀ a ∈ T, ¬ R a v), fun T v => by rw [Finset.mem_filter]⟩
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Finset (Finset α),
      ∀ T, T ∈ 𝒜 ↔ T ⊆ T₁ ∧ (T₁.card : ℝ) ≤ (T.card : ℝ) + θ * ((D T).card : ℝ) :=
    ⟨T₁.powerset.filter (fun T => (T₁.card : ℝ) ≤ (T.card : ℝ) + θ * ((D T).card : ℝ)),
      fun T => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have hne : 𝒜.Nonempty :=
    ⟨T₁, (h𝒜 T₁).mpr ⟨Finset.Subset.refl _,
      le_add_of_nonneg_right (mul_nonneg hθ (Nat.cast_nonneg _))⟩⟩
  obtain ⟨T₂, hT₂, hmin⟩ := Finset.exists_min_image 𝒜 Finset.card hne
  obtain ⟨hsub, hΦ⟩ := (h𝒜 T₂).mp hT₂
  refine ⟨T₂, hsub, ?_, ?_⟩
  · have hDle : ((D T₂).card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun v hv => ((hD T₂ v).mp hv).1)
    have h2 := mul_le_mul_of_nonneg_left hDle hθ
    linarith
  · intro v hvW hex F hF
    obtain ⟨a, ha, hRa⟩ := hex
    by_contra hlt
    have hlt' : (F.card : ℝ) < θ := lt_of_not_ge hlt
    have hFsub : F ⊆ T₂ := fun x hx => ((hF x).mp hx).1
    have haF : a ∈ F := (hF a).mpr ⟨ha, hRa⟩
    have hcard : (T₂ \ F).card + F.card = T₂.card := Finset.card_sdiff_add_card_eq_card hFsub
    have hnew : v ∉ D T₂ := fun h => ((hD T₂ v).mp h).2 a ha hRa
    have hsubD : insert v (D T₂) ⊆ D (T₂ \ F) := by
      intro x hx
      rw [hD]
      rcases Finset.mem_insert.mp hx with hxv | hx
      · rw [hxv]
        exact ⟨hvW, fun b hb hRb =>
          (Finset.mem_sdiff.mp hb).2 ((hF b).mpr ⟨(Finset.mem_sdiff.mp hb).1, hRb⟩)⟩
      · exact ⟨((hD T₂ x).mp hx).1,
          fun b hb => ((hD T₂ x).mp hx).2 b (Finset.mem_sdiff.mp hb).1⟩
    have hDcard : (D T₂).card + 1 ≤ (D (T₂ \ F)).card := by
      rw [← Finset.card_insert_of_notMem hnew]
      exact Finset.card_le_card hsubD
    have hmem : T₂ \ F ∈ 𝒜 := by
      rw [h𝒜]
      refine ⟨Finset.sdiff_subset.trans hsub, ?_⟩
      have h1 : ((T₂ \ F).card : ℝ) + (F.card : ℝ) = (T₂.card : ℝ) := by exact_mod_cast hcard
      have h2 : ((D T₂).card : ℝ) + 1 ≤ ((D (T₂ \ F)).card : ℝ) := by exact_mod_cast hDcard
      have h3 := mul_le_mul_of_nonneg_left h2 hθ
      linarith
    have h4 := hmin (T₂ \ F) hmem
    have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨a, haF⟩
    omega

end RelPrune

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4.H1 := by
  intro δ hδ n S A
  classical
  obtain ⟨A', hsub, hloss, hdeg⟩ := RelPrune.prune_rel
    (fun (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) => p ∈ L)
    S (δ * (n : ℝ)) (by positivity) A
  refine ⟨A', hsub, hloss, ?_⟩
  intro p hp hex
  exact hdeg p hp hex _ (fun L => Finset.mem_filter)
