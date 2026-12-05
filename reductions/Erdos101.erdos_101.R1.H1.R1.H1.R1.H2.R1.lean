import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1

/-!
# Non-vertical triple extraction for three-partite collinear-triple curve capture

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H2` by eliminating vertical collinear triples:

1. `H1` (vertical-triple elimination): since distinct vertical lines are pairwise disjoint on
   `W1 ∪ W2 ∪ W3` and each line-distinct triple in `T` lies on a distinct line containing at
   least three points, at most `|W1 ∪ W2 ∪ W3| / 3` triples in `T` lie on vertical lines,
   leaving a dense subfamily `T' ⊆ T` (`|T'| ≥ (η / 2) |W1 ∪ W2 ∪ W3|^2`) whose triples have
   pairwise distinct first coordinates.
2. `H2` (non-vertical three-partite curve capture): any quadratic family of non-vertical
   line-distinct collinear triples across three pairwise disjoint point sets places a positive
   proportion of their union on a bounded-degree nonzero curve.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Vertical-triple elimination: a quadratic family of line-distinct collinear triples across
three pairwise disjoint sets contains at least half as many triples with pairwise distinct
first coordinates. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T.card →
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∃ T' ⊆ T, (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T'.card ∧
          ∀ e ∈ T', e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0

/-- Curve capture from a quadratic family of non-vertical line-distinct collinear triples
across three pairwise disjoint planar point sets. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
        η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T'.card →
        (∀ e ∈ T', e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
          e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
        (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

/-- Reducing three-partite collinear-triple curve capture to non-vertical triples. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 η hη
  obtain ⟨N₁, hN₁⟩ := h1 η hη
  obtain ⟨d, c, hc, N₂, hN₂⟩ := h2 (η / 2) (by linarith)
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hcap T hTcard hTmem hTinj
  obtain ⟨T', hT'sub, hT'card, hnonv⟩ :=
    hN₁ W1 W2 W3 hd12 hd13 hd23 ((le_max_left N₁ N₂).trans hN) hcap T hTcard hTmem hTinj
  refine hN₂ W1 W2 W3 hd12 hd13 hd23 ((le_max_right N₁ N₂).trans hN) hcap T' hT'card ?_
    (hTinj.mono (Finset.coe_subset.mpr hT'sub))
  intro e he
  obtain ⟨h1m, h2m, h3m, hcol⟩ := hTmem e (hT'sub he)
  obtain ⟨hn1, hn2, hn3⟩ := hnonv e he
  exact ⟨h1m, h2m, h3m, hcol, hn1, hn2, hn3⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1
