import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1
import Mathlib

/-!
# Pair Counting for Four-Point Lines (`Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R1.H2.R1.H1`)

Proves `12 * D.card ≤ S.card * (S.card - 1)` for any finite family `D` of four-point lines of `S`
by double-counting point-line incidences (`4 * D.card = ∑ p ∈ S, deg_D(p)`) and bounding each
point degree via pairwise-disjoint three-point punctured fibers (`3 * deg_D(p) ≤ S.card - 1`).
-/

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma filter_card_eq_ncard (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (S.filter (fun p => p ∈ L)).card = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

private lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  rw [filter_card_eq_ncard]
  exact hL.2

private lemma line_through_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma three_line_deg_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hpS : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let Ap := A.filter (fun L => p ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hfib_card (L : AffineSubspace ℝ ℝ²) (hL : L ∈ Ap) : (fib L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have hp_in : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
    dsimp only [fib]
    rw [Finset.card_erase_of_mem hp_in, four_points_card (hA L hLA)]
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨hLA₁, hpL₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)
    obtain ⟨hLA₂, hpL₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)
    apply Finset.disjoint_left.mpr
    intro q hq₁ hq₂
    obtain ⟨hqp, hqS₁⟩ := Finset.mem_erase.mp hq₁
    obtain ⟨_, hqS₂⟩ := Finset.mem_erase.mp hq₂
    have e1 := line_through_four (hA L₁ hLA₁) hpL₁ (Finset.mem_filter.mp hqS₁).2 hqp.symm
    have e2 := line_through_four (hA L₂ hLA₂) hpL₂ (Finset.mem_filter.mp hqS₂).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hsub : Ap.biUnion fib ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqSL⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqSL).1⟩
  calc
    3 * Ap.card = ∑ L ∈ Ap, (fib L).card := by
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Ap.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hpS

private lemma bipartite_inc_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (R : α → β → Prop) [DecidableRel R] :
    ∑ u ∈ U, (V.filter (fun v => R u v)).card = ∑ v ∈ V, (U.filter (fun u => R u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1.H1 := by
  intro S D hD
  have hinc : 4 * D.card = ∑ p ∈ S, (D.filter (fun L => p ∈ L)).card := by
    calc
      4 * D.card = ∑ L ∈ D, (S.filter (fun p => p ∈ L)).card := by
        have h4 : ∀ L ∈ D, (S.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
          four_points_card (hD L hL)
        rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ p ∈ S, (D.filter (fun L => p ∈ L)).card :=
        bipartite_inc_eq D S (fun L p => p ∈ L)
  calc
    12 * D.card = 3 * (4 * D.card) := by ring
    _ = 3 * ∑ p ∈ S, (D.filter (fun L => p ∈ L)).card := by rw [hinc]
    _ = ∑ p ∈ S, 3 * (D.filter (fun L => p ∈ L)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ S, (S.card - 1) :=
      Finset.sum_le_sum (fun p hp => three_line_deg_bound hD hp)
    _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
