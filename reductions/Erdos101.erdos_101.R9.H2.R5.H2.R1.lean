import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5

-- Reduction Erdos101.erdos_101.R9.H2.R5.H2.R1 of step Erdos101.erdos_101.R9.H2.R5.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1

open scoped Classical

-- In a generic affine chart, sort the projected coordinates into equal-size blocks.
-- Each pair in a common block spoils at most one line. Average the remaining
-- lines over quadruples of blocks and enlarge the chosen blocks into adjacent slabs.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
    (∀ w ∈ W, w ≠ 0 ∧ 4 ≤ (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card) →
    δ * (V.card : ℝ) ^ 2 ≤ W.card →
    ∃ S ⊆ W, ∃ f g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∃ c : Fin 5 → ℝ,
      StrictMono c ∧ (∀ v ∈ V, g v ≠ 0) ∧
      η * (V.card : ℝ) ^ 2 ≤ S.card ∧
      ∀ w ∈ S, ∀ i : Fin 4, ∃ v ∈ V, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧ c i.castSucc < f v / g v ∧ f v / g v < c i.succ

-- Sparse transversal lines for four consecutive slabs in a single affine chart.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0) →
    ∀ f g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ c : Fin 5 → ℝ,
      StrictMono c → (∀ v ∈ V, g v ≠ 0) →
      (∀ w ∈ W, ∀ i : Fin 4, ∃ v ∈ V, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧ c i.castSucc < f v / g v ∧ f v / g v < c i.succ) →
      (W.card : ℝ) < η * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R5.H2 := by
  intro extract sparse δ hδ _
  obtain ⟨η, hη, n, hn⟩ := extract δ hδ
  obtain ⟨m, hm⟩ := sparse η hη
  refine ⟨max n m, ?_⟩
  intro V A B W hV hv hind hA hB hab _ _ _ _ hcap hline hw _ _
  by_contra! hdense
  have hfour : ∀ w ∈ W, w ≠ 0 ∧ 4 ≤ (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card := by
    intro w hwmem
    obtain ⟨hne, ha, hb⟩ := hline w hwmem
    refine ⟨hne, ?_⟩
    let p := fun v : Fin 3 → ℝ => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    have hdis : Disjoint (A.filter p) (B.filter p) :=
      hab.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : A.filter p ∪ B.filter p ⊆ V.filter p := by
      rw [← Finset.filter_union]
      exact Finset.filter_subset_filter _ (Finset.union_subset hA hB)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at hcard
    change (A.filter p).card = 2 at ha
    change (B.filter p).card = 2 at hb
    simpa [ha, hb, p] using hcard
  obtain ⟨S, hS, f, g, c, hc, hg, hsize, hhit⟩ :=
    hn V W (le_trans (le_max_left _ _) hV) hv hind hw hfour hdense
  exact (not_lt_of_ge hsize) (hm V S (le_trans (le_max_right _ _) hV) hv hind
    (fun u hu v hv' => hw u (hS hu) v (hS hv')) hcap
    (fun w hw' => (hline w (hS hw')).1) f g c hc hg hhit)

end OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1
