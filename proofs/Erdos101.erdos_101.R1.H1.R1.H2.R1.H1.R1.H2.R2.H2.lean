import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2

namespace ScratchR1H1R1H2R1H1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma line_eq_of_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

private lemma line_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p ∈ L)).card)
  have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hTsub hx)).1
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    collinear_finset_of_subset_line fun x hx => (Finset.mem_filter.mp (hTsub hx)).2
  exact hnc (T : Set ℝ²) hTS T.finite_toSet (by rw [Set.ncard_coe_finset]; exact hTcard) hTcol

theorem r2_h2 :
    ∀ δ : ℝ, 0 < δ →
      ∀ S : Finset ℝ², ∀ F : MvPolynomial (Fin 2) ℝ,
        ∀ p : ℝ², eval (fun i => p i) F ≠ 0 →
        ∀ A' : Finset (AffineSubspace ℝ ℝ²), δ * S.card ≤ A'.card →
          (∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
          2 * δ * S.card ≤ (S.filter (fun x => eval (fun i => x i) F = 0)).card := by
  intro δ _ S F p hpF A' hAcard hA
  let Z := S.filter (fun x => eval (fun i => x i) F = 0)
  let f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)
  have hdisj : (A' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint f := by
    intro L1 hL1 L2 hL2 hne
    change Disjoint (f L1) (f L2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, hxL1, hxF⟩ := Finset.mem_filter.mp hx1
    obtain ⟨_, hxL2, _⟩ := Finset.mem_filter.mp hx2
    have hxp : x ≠ p := fun h => hpF (h ▸ hxF)
    have h1 : line[ℝ, p, x] = L1 := line_eq_of_four_line (hA L1 hL1).2.1 (hA L1 hL1).1 hxL1 hxp.symm
    have h2 : line[ℝ, p, x] = L2 := line_eq_of_four_line (hA L2 hL2).2.1 (hA L2 hL2).1 hxL2 hxp.symm
    exact hne (h1.symm.trans h2)
  have hsub : A'.biUnion f ⊆ Z := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxS, _, hxF⟩ := Finset.mem_filter.mp hxL
    exact Finset.mem_filter.mpr ⟨hxS, hxF⟩
  have hnat : 2 * A'.card ≤ Z.card := by
    calc 2 * A'.card = ∑ _L ∈ A', 2 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A', (f L).card := Finset.sum_le_sum fun L hL => (hA L hL).2.2
      _ = (A'.biUnion f).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Z.card := Finset.card_le_card hsub
  have hnatR : (2 : ℝ) * (A'.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hnat
  linarith

end ScratchR1H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2.H2 := ScratchR1H1R1H2R1H1.r2_h2
