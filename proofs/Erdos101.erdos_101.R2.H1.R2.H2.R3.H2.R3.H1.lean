import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3
import Mathlib
open scoped EuclideanGeometry
open EuclideanGeometry
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3.H1 := by
  intro T B L4 hL
  classical
  let F := L4.filter fun L => ∃ b ∈ B, b ∈ L
  have hE : ∀ L : {L // L ∈ F}, ∃ p : ℝ² × ℝ², p.1 ∈ B ∧ p.2 ∈ T ∧
      p.1 ∈ (L : AffineSubspace ℝ ℝ²) ∧ p.2 ∈ (L : AffineSubspace ℝ ℝ²) ∧ p.1 ≠ p.2 := by
    intro L
    obtain ⟨b, hb, hbL⟩ := (Finset.mem_filter.mp L.property).2
    obtain ⟨⟨u, hu, v, hv, huv, huvL⟩, _⟩ := hL _ (Finset.mem_filter.mp L.property).1
    refine ⟨(b, if u = b then v else u), hb, ?_, hbL, ?_, ?_⟩
    · split_ifs with h <;> assumption
    · split_ifs with h
      · rw [← huvL]; exact right_mem_affineSpan_pair ℝ u v
      · rw [← huvL]; exact left_mem_affineSpan_pair ℝ u v
    · split_ifs with h
      · exact fun hq => huv (h.trans hq)
      · exact fun hbq => h hbq.symm
  let d := fun L : {L // L ∈ F} => Classical.choose (hE L)
  let phi : {L // L ∈ F} → {p : ℝ² × ℝ² // p ∈ B ×ˢ T} := fun L =>
    ⟨d L, Finset.mem_product.mpr ⟨(Classical.choose_spec (hE L)).1, (Classical.choose_spec (hE L)).2.1⟩⟩
  have hi : Function.Injective phi := by
    intro X Y e
    apply Subtype.ext
    have sX := (Classical.choose_spec (hE X)).2.2
    have sY := (Classical.choose_spec (hE Y)).2.2
    have eq : d X = d Y := congrArg Subtype.val e
    have h1 : (d X).1 ∈ (X : AffineSubspace ℝ ℝ²) := by simpa using sX.1
    have h2 : (d X).2 ∈ (X : AffineSubspace ℝ ℝ²) := by simpa using sX.2.1
    have h3 : (d X).1 ≠ (d X).2 := by simpa using sX.2.2
    have h4 : (d X).1 ∈ (Y : AffineSubspace ℝ ℝ²) := by simpa [congrArg Prod.fst eq] using sY.1
    have h5 : (d X).2 ∈ (Y : AffineSubspace ℝ ℝ²) := by simpa [congrArg Prod.snd eq] using sY.2.1
    exact (OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor
      (hL _ (Finset.mem_filter.mp X.property).1) h1 h2 h3).symm.trans
      (OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor
      (hL _ (Finset.mem_filter.mp Y.property).1) h4 h5 h3)
  simpa [F] using Fintype.card_le_of_injective phi hi
