import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2

/- Pair counting. A line with exactly four points of `U` contains `C(4, 2) = 6` pairs of points of
`U`. Two distinct points of a line `affineSpan {a, b}` span that same line, so distinct lines share
no pair. Hence `6 * #(four-point lines) ≤ C(|U|, 2)`, and `12 * #(four-point lines) ≤ |U| ^ 2`. -/

open EuclideanGeometry

namespace PairCount

/-- Two distinct points of a line spanned by two points span that line. -/
lemma line_eq_span_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
    affineSpan ℝ ({a, b} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hle : affineSpan ℝ ({p, q} : Set ℝ²) ≤ affineSpan ℝ ({a, b} : Set ℝ²) :=
    affineSpan_pair_le_of_mem_of_mem hp hq
  symm
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ?_ hle
  · apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  · exact ⟨p, mem_affineSpan ℝ (Set.mem_insert _ _)⟩

/-- At most `|U| ^ 2 / 12` lines contain exactly four points of `U`. -/
lemma twelve_mul_lines4_le (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card ^ 2 := by
  classical
  have hfin : (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
    refine ((U ×ˢ U : Finset (ℝ² × ℝ²)).finite_toSet.image
      (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²))).subset ?_
    intro L hL
    obtain ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩ := hL
    exact ⟨(p, q), by simp [hp, hq], rfl⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set F := hfin.toFinset
  have hcard4 : ∀ L ∈ F, (U.filter (fun x => x ∈ L)).card = 4 := by
    intro L hL
    rw [Set.Finite.mem_toFinset] at hL
    rw [← hL.2, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' →
      Disjoint ((U.filter (fun x => x ∈ L)).powersetCard 2)
        ((U.filter (fun x => x ∈ L')).powersetCard 2) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_powersetCard] at hs hs'
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs.2
    have hpL : p ∈ L := (Finset.mem_filter.mp (hs.1 (by simp))).2
    have hqL : q ∈ L := (Finset.mem_filter.mp (hs.1 (by simp))).2
    have hpL' : p ∈ L' := (Finset.mem_filter.mp (hs'.1 (by simp))).2
    have hqL' : q ∈ L' := (Finset.mem_filter.mp (hs'.1 (by simp))).2
    rw [Set.Finite.mem_toFinset] at hL hL'
    obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hL
    obtain ⟨⟨a', -, b', -, hab', rfl⟩, -⟩ := hL'
    exact hne ((line_eq_span_of_mem hab hpq hpL hqL).trans
      (line_eq_span_of_mem hab' hpq hpL' hqL').symm)
  have hsum : ∑ L ∈ F, ((U.filter (fun x => x ∈ L)).powersetCard 2).card = 6 * F.card := by
    rw [Finset.sum_congr rfl fun L hL => by rw [Finset.card_powersetCard, hcard4 L hL]]
    simp [mul_comm, Nat.choose]
  have hle : ∑ L ∈ F, ((U.filter (fun x => x ∈ L)).powersetCard 2).card ≤ U.card.choose 2 := by
    rw [← Finset.card_biUnion hdisj, ← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro s hs
    obtain ⟨L, -, hs⟩ := Finset.mem_biUnion.mp hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨hs.1.trans (Finset.filter_subset _ _), hs.2⟩
  have hch : U.card.choose 2 * 2 ≤ U.card ^ 2 := by
    rw [Nat.choose_two_right]
    calc U.card * (U.card - 1) / 2 * 2 ≤ U.card * (U.card - 1) := Nat.div_mul_le_self _ _
      _ ≤ U.card * U.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = U.card ^ 2 := (sq _).symm
  rw [hsum] at hle
  linarith

end PairCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2.H1 := by
  intro U
  exact PairCount.twelve_mul_lines4_le U

-- re-run check now that the split has merged
