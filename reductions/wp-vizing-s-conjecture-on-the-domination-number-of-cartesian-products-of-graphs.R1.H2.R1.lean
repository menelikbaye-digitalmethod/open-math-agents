import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1
import Mathlib

/-!
Vizing's Conjecture for `3 ≤ γ(G), γ(H)` (`OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.H2`):
Jacobson–Kinch `2`-packing theorem (`ρ = γ`) and Barcalkin–German clique-partition split.

-- Credit: @ihateSAS, @shunendo181-boop

Proves `OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.H2`
unconditionally whenever either `G` or `H` admits a `2`-packing of cardinality equal to its domination
number (covering all trees via Meir–Moon, `C_{3k}`, `P_n`, edgeless graphs, and star unions by slicing
a minimum dominating set of `G □ H` across the pairwise disjoint closed neighborhoods of the `2`-packing),
and splits remaining `(G, H)` pairs into Barcalkin–German's decomposable regime (`H1`, at least one factor
partitionable into `γ` cliques) and the open core (`H2`).
-/

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph

private lemma two_packing_left {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hpack : ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  rcases hpack with ⟨P, hP_card, hP_disj⟩
  obtain ⟨D, hD_card, hD_dom⟩ :=
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.exists_min
      (G □ H)
  let slice : V → Finset (V × W) := fun p =>
    D.filter (fun x : V × W => x.1 = p ∨ G.Adj x.1 p)
  have hdisj : (P : Set V).PairwiseDisjoint slice := by
    intro p₁ hp₁ p₂ hp₂ hp_ne
    change Disjoint (slice p₁) (slice p₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hP_disj p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂) hp_ne x.1
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hbi_sub : P.biUnion slice ⊆ D := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
    exact (Finset.mem_filter.mp hxp).1
  have hsum_le_D : (∑ p ∈ P, (slice p).card) ≤ dominationNumber (G □ H) := by
    rw [← Finset.card_biUnion hdisj, ← hD_card]
    exact Finset.card_le_card hbi_sub
  have hslice_ge : ∀ p ∈ P, dominationNumber H ≤ (slice p).card := by
    intro p _
    refine le_trans
      (OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.le_card
        H ((slice p).image Prod.snd) ?_)
      Finset.card_image_le
    intro w
    rcases hD_dom (p, w) with hmem | ⟨s, hsD, hadj⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨(p, w), Finset.mem_filter.mpr ⟨hmem, Or.inl rfl⟩, rfl⟩
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hG, hw⟩ | ⟨hH, hp_eq⟩
      · left
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, Finset.mem_filter.mpr ⟨hsD, Or.inr hG.symm⟩, hw.symm⟩
      · right
        refine ⟨s.2, ?_, hH⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, Finset.mem_filter.mpr ⟨hsD, Or.inl hp_eq.symm⟩, rfl⟩
  calc dominationNumber G * dominationNumber H
      = ∑ _ ∈ P, dominationNumber H := by
          rw [Finset.sum_const, smul_eq_mul, hP_card]
    _ ≤ ∑ p ∈ P, (slice p).card := Finset.sum_le_sum hslice_ge
    _ ≤ dominationNumber (G □ H) := hsum_le_D

private lemma two_packing_right {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hpack : ∃ Q : Finset W, Q.card = dominationNumber H ∧
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  rcases hpack with ⟨Q, hQ_card, hQ_disj⟩
  obtain ⟨D, hD_card, hD_dom⟩ :=
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.exists_min
      (G □ H)
  let slice : W → Finset (V × W) := fun q =>
    D.filter (fun x : V × W => x.2 = q ∨ H.Adj x.2 q)
  have hdisj : (Q : Set W).PairwiseDisjoint slice := by
    intro q₁ hq₁ q₂ hq₂ hq_ne
    change Disjoint (slice q₁) (slice q₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hQ_disj q₁ (Finset.mem_coe.mp hq₁) q₂ (Finset.mem_coe.mp hq₂) hq_ne x.2
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hbi_sub : Q.biUnion slice ⊆ D := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
    exact (Finset.mem_filter.mp hxq).1
  have hsum_le_D : (∑ q ∈ Q, (slice q).card) ≤ dominationNumber (G □ H) := by
    rw [← Finset.card_biUnion hdisj, ← hD_card]
    exact Finset.card_le_card hbi_sub
  have hslice_ge : ∀ q ∈ Q, dominationNumber G ≤ (slice q).card := by
    intro q _
    refine le_trans
      (OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.le_card
        G ((slice q).image Prod.fst) ?_)
      Finset.card_image_le
    intro v
    rcases hD_dom (v, q) with hmem | ⟨s, hsD, hadj⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨(v, q), Finset.mem_filter.mpr ⟨hmem, Or.inl rfl⟩, rfl⟩
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hG, hq_eq⟩ | ⟨hH, hv_eq⟩
      · right
        refine ⟨s.1, ?_, hG⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, Finset.mem_filter.mpr ⟨hsD, Or.inl hq_eq.symm⟩, rfl⟩
      · left
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨s, Finset.mem_filter.mpr ⟨hsD, Or.inr hH.symm⟩, hv_eq.symm⟩
  calc dominationNumber G * dominationNumber H
      = dominationNumber H * dominationNumber G := mul_comm _ _
    _ = ∑ _ ∈ Q, dominationNumber G := by
          rw [Finset.sum_const, smul_eq_mul, hQ_card]
    _ ≤ ∑ q ∈ Q, (slice q).card := Finset.sum_le_sum hslice_ge
    _ ≤ dominationNumber (G □ H) := hsum_le_D

/-- Barcalkin–German (1979): Vizing's conjecture when `3 ≤ γ(G), γ(H)`, neither factor has a `γ`-sized `2`-packing, and at least one factor admits a `γ`-clique partition. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ dominationNumber G → 3 ≤ dominationNumber H →
    (¬ ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) →
    (¬ ∃ Q : Finset W, Q.card = dominationNumber H ∧
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)) →
    ((∃ c : V → Fin (dominationNumber G), ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) ∨
     (∃ c : W → Fin (dominationNumber H), ∀ u v : W, u ≠ v → c u = c v → H.Adj u v)) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

/-- Vizing's conjecture open core: `3 ≤ γ(G), γ(H)` when neither factor admits a `γ`-sized `2`-packing nor a `γ`-clique partition. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ dominationNumber G → 3 ≤ dominationNumber H →
    (¬ ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) →
    (¬ ∃ Q : Finset W, Q.card = dominationNumber H ∧
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)) →
    (¬ ((∃ c : V → Fin (dominationNumber G), ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) ∨
        (∃ c : W → Fin (dominationNumber H), ∀ u v : W, u ≠ v → c u = c v → H.Adj u v))) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

theorem main :
    H1 → H2 →
      OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.H2 := by
  intro h1 h2 V W _ _ G H hG3 hH3
  by_cases hpackG : ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)
  · exact two_packing_left G H hpackG
  · by_cases hpackH : ∃ Q : Finset W, Q.card = dominationNumber H ∧
        ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)
    · exact two_packing_right G H hpackH
    · by_cases hclique :
          (∃ c : V → Fin (dominationNumber G), ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) ∨
          (∃ c : W → Fin (dominationNumber H), ∀ u v : W, u ≠ v → c u = c v → H.Adj u v)
      · exact h1 G H hG3 hH3 hpackG hpackH hclique
      · exact h2 G H hG3 hH3 hpackG hpackH hclique

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1
