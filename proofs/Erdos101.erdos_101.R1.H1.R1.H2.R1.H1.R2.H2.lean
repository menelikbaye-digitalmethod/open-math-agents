import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R2
-- Credit: @salesforceMekel
-- Every line of the family is spanned by two points, so two of them sharing the centre p and a
-- second point coincide. A zero of F on such a line differs from p, hence the zero sets on distinct
-- lines are disjoint, and each has at least two elements.

open EuclideanGeometry MvPolynomial

/-- A line with four points of `S` is the line through any two distinct points on it. -/
lemma OMA.line_eq_of_mem {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p x : ℝ²} (hp : p ∈ L) (hx : x ∈ L) (hne : p ≠ x) :
    line[ℝ, p, x] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have hc : Collinear ℝ ((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) := by
    show Module.rank ℝ (line[ℝ, a, b]).direction ≤ 1
    rw [direction_affineSpan]
    exact collinear_pair ℝ a b
  rw [hc.affineSpan_eq_of_ne hp hx hne, AffineSubspace.affineSpan_coe]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R2.H2 := by
  classical
  intro δ hδ S F p hp A' hA hL
  have key : ∀ L ∈ A', ∃ T : Finset ℝ², T ⊆ S ∧ 2 ≤ T.card ∧
      ∀ x ∈ T, x ∈ L ∧ eval (fun i => x i) F = 0 := by
    intro L h
    exact ⟨_, Finset.filter_subset _ _, (hL L h).2.2, fun x hx => (Finset.mem_filter.mp hx).2⟩
  choose! T hTS hT2 hTm using key
  have hdisj : (A' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint T := by
    intro L1 h1 L2 h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hxp : p ≠ x := by
      intro h
      subst h
      exact hp (hTm L1 h1 _ hx1).2
    exact hne ((OMA.line_eq_of_mem (hL L1 h1).2.1 (hL L1 h1).1 (hTm L1 h1 x hx1).1 hxp).symm.trans
      (OMA.line_eq_of_mem (hL L2 h2).2.1 (hL L2 h2).1 (hTm L2 h2 x hx2).1 hxp))
  have h2 : 2 * A'.card ≤ (A'.biUnion T).card := by
    rw [Finset.card_biUnion hdisj]
    calc 2 * A'.card = ∑ _L ∈ A', 2 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A', (T L).card := Finset.sum_le_sum hT2
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card (s := A'.biUnion T) ?_))
  · have h3 : (2 : ℝ) * A'.card ≤ ((A'.biUnion T).card : ℝ) := by exact_mod_cast h2
    linarith
  · intro x hx
    obtain ⟨L, hLm, hxL⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_filter.mpr ⟨hTS L hLm hxL, (hTm L hLm x hxL).2⟩
