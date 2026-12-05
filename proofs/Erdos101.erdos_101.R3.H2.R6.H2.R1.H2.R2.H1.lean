import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2
import Mathlib

/-! Pruning four-point lines to lines with pairwise disjoint witness sets.
Fix one witness set per point: an anchor witnesses itself, any other point of U gets the four
anchors of two distinct secants through it. A line of A has exactly four points of U. Keep the
lines whose four points have pairwise disjoint witness sets. A discarded line is the span of two of
its points with overlapping witness sets. A fixed anchor a lies in the witness set of a only among
the anchors, and otherwise only of non-anchors on a line through a and a second anchor; such a
line holds at most four points of U, two of them anchors. So each anchor is in at most 1 + 2|B|
witness sets, each point overlaps at most 4(1 + 2|B|) others, and at most 4(1 + 2|B|)|U| lines
are discarded. -/

namespace PruneWitness

open EuclideanGeometry Finset
open scoped Classical

/- The next two lemmas are copied from the merged proof
proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.lean by DPS0340. -/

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

/-- A line through two points holds at most four points of a set with no five collinear. -/
private lemma pair_line_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ²) : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  have hgt' := not_le.mp hgt
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hTsub hx)).1
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    collinear_finset_of_subset_line fun x hx => (Finset.mem_filter.mp (hTsub hx)).2
  exact hnc (T : Set ℝ²) hTS T.finite_toSet (by rw [Set.ncard_coe_finset]; exact hTcard) hTcol

/-- Off the anchors, a line through two distinct anchors holds at most two points. -/
private lemma off_anchor_card_le_two {U B : Finset ℝ²} (hBU : B ⊆ U)
    (hnc : NonCollinearFor 5 (U : Set ℝ²)) {a y : ℝ²} (ha : a ∈ B) (hy : y ∈ B) (hne : a ≠ y) :
    ((U \ B).filter (fun q => q ∈ line[ℝ, a, y])).card ≤ 2 := by
  set S := U.filter (fun p => p ∈ line[ℝ, a, y]) with hS
  have h4 : S.card ≤ 4 := pair_line_card_le_four hnc a y
  have hpair : ({a, y} : Finset ℝ²) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨hBU ha, left_mem_affineSpan_pair ℝ _ _⟩
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_filter.mpr ⟨hBU hy, right_mem_affineSpan_pair ℝ _ _⟩
  have hsub : (U \ B).filter (fun q => q ∈ line[ℝ, a, y]) ⊆ S \ {a, y} := by
    intro q hq
    obtain ⟨hqUB, hqL⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqU, hqB⟩ := Finset.mem_sdiff.mp hqUB
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqU, hqL⟩, ?_⟩
    intro hq2
    rcases Finset.mem_insert.mp hq2 with rfl | hq2
    · exact hqB ha
    · rw [Finset.mem_singleton] at hq2
      subst hq2
      exact hqB hy
  have hcard := Finset.card_sdiff_add_card_eq_card hpair
  rw [Finset.card_pair hne] at hcard
  have := Finset.card_le_card hsub
  omega

/-- Witness sets: an anchor witnesses itself, any other point gets the four anchors of two
secants through it. -/
private lemma exists_witness (U B : Finset ℝ²)
    (hsup : ∀ p ∈ U, (p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) :
    ∀ p : ℝ², ∃ w : Finset ℝ², w ⊆ B ∧ w.card ≤ 4 ∧
      (p ∈ U → (p ∈ w ∨ ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w, ∃ d ∈ w,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) ∧
      (p ∈ B → w = {p}) ∧
      (p ∉ B → ∀ x ∈ w, ∃ y ∈ B, x ≠ y ∧ p ∈ line[ℝ, x, y]) := by
  intro p
  by_cases hpB : p ∈ B
  · refine ⟨{p}, Finset.singleton_subset_iff.mpr hpB, by simp, fun _ => Or.inl (by simp),
      fun _ => rfl, fun h => absurd hpB h⟩
  by_cases hpU : p ∈ U
  · rcases hsup p hpU with h | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpab, hpcd⟩
    · exact absurd h hpB
    · refine ⟨{a, b, c, d}, ?_, Finset.card_le_four, ?_, fun h => absurd h hpB, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · intro _
        exact Or.inr ⟨a, by simp, b, by simp, c, by simp, d, by simp, hab, hcd, hne, hpab, hpcd⟩
      · intro _ x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨b, hb, hab, hpab⟩
        · exact ⟨a, ha, fun h => hab h.symm, by rw [Set.pair_comm]; exact hpab⟩
        · exact ⟨d, hd, hcd, hpcd⟩
        · exact ⟨c, hc, fun h => hcd h.symm, by rw [Set.pair_comm]; exact hpcd⟩
  · exact ⟨∅, Finset.empty_subset _, by simp, fun h => absurd h hpU, fun h => absurd h hpB,
      fun _ x hx => absurd hx (Finset.notMem_empty x)⟩

theorem prune : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2.H1 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2.H1]
  intro U B hBU hnc hsup A hA
  choose w hwB hw4 hwS hwself hwoff using exists_witness U B hsup
  -- each anchor lies in the witness sets of at most 1 + 2|B| points
  have hanchor : ∀ a ∈ B, (U.filter (fun q => a ∈ w q)).card ≤ 1 + 2 * B.card := by
    intro a ha
    have hsub : U.filter (fun q => a ∈ w q) ⊆
        {a} ∪ (B.erase a).biUnion (fun y => (U \ B).filter (fun q => q ∈ line[ℝ, a, y])) := by
      intro q hq
      obtain ⟨hqU, haq⟩ := Finset.mem_filter.mp hq
      by_cases hqB : q ∈ B
      · rw [hwself q hqB, Finset.mem_singleton] at haq
        subst haq
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · obtain ⟨y, hyB, hay, hqline⟩ := hwoff q hqB a haq
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩)
        · exact Finset.mem_erase.mpr ⟨fun h => hay h.symm, hyB⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqU, hqB⟩, hqline⟩
    calc (U.filter (fun q => a ∈ w q)).card
        ≤ ({a} ∪ (B.erase a).biUnion
            (fun y => (U \ B).filter (fun q => q ∈ line[ℝ, a, y]))).card := Finset.card_le_card hsub
      _ ≤ ({a} : Finset ℝ²).card + ((B.erase a).biUnion
            (fun y => (U \ B).filter (fun q => q ∈ line[ℝ, a, y]))).card := Finset.card_union_le _ _
      _ ≤ 1 + ∑ y ∈ B.erase a, ((U \ B).filter (fun q => q ∈ line[ℝ, a, y])).card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ 1 + ∑ y ∈ B.erase a, 2 := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro y hy
          obtain ⟨hya, hyB⟩ := Finset.mem_erase.mp hy
          exact off_anchor_card_le_two hBU hnc ha hyB (fun h => hya h.symm)
      _ ≤ 1 + 2 * B.card := by
          rw [Finset.sum_const, smul_eq_mul]
          have := Finset.card_erase_le (s := B) (a := a)
          omega
  -- each point overlaps the witness sets of at most 4(1 + 2|B|) points
  have hpoint : ∀ p ∈ U, (U.filter (fun q => ¬ Disjoint (w p) (w q))).card ≤ 4 * (1 + 2 * B.card) := by
    intro p hp
    have hsub : U.filter (fun q => ¬ Disjoint (w p) (w q)) ⊆
        (w p).biUnion (fun a => U.filter (fun q => a ∈ w q)) := by
      intro q hq
      obtain ⟨hqU, hdis⟩ := Finset.mem_filter.mp hq
      obtain ⟨a, hap, haq⟩ := Finset.not_disjoint_iff.mp hdis
      exact Finset.mem_biUnion.mpr ⟨a, hap, Finset.mem_filter.mpr ⟨hqU, haq⟩⟩
    calc (U.filter (fun q => ¬ Disjoint (w p) (w q))).card
        ≤ ((w p).biUnion (fun a => U.filter (fun q => a ∈ w q))).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ w p, (U.filter (fun q => a ∈ w q)).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ w p, (1 + 2 * B.card) := by
          apply Finset.sum_le_sum
          intro a ha
          exact hanchor a (hwB p ha)
      _ = (w p).card * (1 + 2 * B.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * (1 + 2 * B.card) := Nat.mul_le_mul_right _ (hw4 p)
  -- ordered pairs of distinct points with overlapping witness sets
  set P := (U ×ˢ U).filter (fun pq => pq.1 ≠ pq.2 ∧ ¬ Disjoint (w pq.1) (w pq.2)) with hP
  have hPcard : P.card ≤ U.card * (4 * (1 + 2 * B.card)) := by
    have hsub : P ⊆ U.biUnion (fun p =>
        (U.filter (fun q => ¬ Disjoint (w p) (w q))).image (fun q => (p, q))) := by
      intro pq hpq
      obtain ⟨hmem, _, hdis⟩ := Finset.mem_filter.mp hpq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_biUnion.mpr ⟨pq.1, h1, Finset.mem_image.mpr ⟨pq.2, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨h2, hdis⟩
    calc P.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ U, ((U.filter (fun q => ¬ Disjoint (w p) (w q))).image (fun q => (p, q))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ U, (4 * (1 + 2 * B.card)) := by
          apply Finset.sum_le_sum
          intro p hp
          exact Finset.card_image_le.trans (hpoint p hp)
      _ = U.card * (4 * (1 + 2 * B.card)) := by rw [Finset.sum_const, smul_eq_mul]
  -- the good lines
  set K := A.filter (fun L => ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → Disjoint (w p) (w q))
    with hK
  have hbad : A.filter (fun L => ¬ (∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q →
      Disjoint (w p) (w q))) ⊆ P.image (fun pq => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨hLA, hnot⟩ := Finset.mem_filter.mp hL
    push Not at hnot
    obtain ⟨p, hp, q, hq, hpL, hqL, hpq, hdis⟩ := hnot
    refine Finset.mem_image.mpr ⟨(p, q), ?_, line_eq_of_four_line (hA L hLA) hpL hqL hpq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq, hdis⟩
  refine ⟨K, Finset.filter_subset _ _, ?_, ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (fun L => ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → Disjoint (w p) (w q))
    have h1 := Finset.card_le_card hbad
    have h2 := (Finset.card_image_le (s := P) (f := fun pq => line[ℝ, pq.1, pq.2]))
    have h3 : U.card * (4 * (1 + 2 * B.card)) ≤ 12 * (B.card + 1) * U.card := by
      have : 4 * (1 + 2 * B.card) ≤ 12 * (B.card + 1) := by omega
      calc U.card * (4 * (1 + 2 * B.card)) ≤ U.card * (12 * (B.card + 1)) :=
            Nat.mul_le_mul_left _ this
        _ = 12 * (B.card + 1) * U.card := by ring
    rw [← hK] at hsplit
    omega
  · intro L hLK
    obtain ⟨hLA, hgood⟩ := Finset.mem_filter.mp hLK
    set s := U.filter (fun p => p ∈ L) with hs
    have hscard : s.card = 4 := by
      have h := (hA L hLA).2
      have hcoe : (↑L ∩ (U : Set ℝ²)) = ((s : Finset ℝ²) : Set ℝ²) := by
        ext z
        simp [hs, and_comm]
      rw [hcoe, Set.ncard_coe_finset] at h
      exact h
    let e : {z // z ∈ s} ≃ Fin 4 := s.equivFinOfCardEq hscard
    let x : Fin 4 ↪ ℝ² := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hxs : ∀ i, x i ∈ s := fun i => (e.symm i).2
    refine ⟨x, fun i => w (x i), ?_, ?_⟩
    · intro i
      obtain ⟨hxU, hxL⟩ := Finset.mem_filter.mp (hxs i)
      exact ⟨hxU, hxL, hwB _, hw4 _, hwS _ hxU⟩
    · intro i j hij
      obtain ⟨hxU, hxL⟩ := Finset.mem_filter.mp (hxs i)
      obtain ⟨hyU, hyL⟩ := Finset.mem_filter.mp (hxs j)
      exact hgood _ hxU _ hyU hxL hyL (fun h => hij (x.injective h))

end PruneWitness

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R2.H1 := PruneWitness.prune
