import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1
import Mathlib
open Finset

-- Step Erdos101.erdos_101.R12.H2.R1.H1: counting in a partial linear space of four-point blocks.
-- The blocks {q.1, q.2.1, q.2.2.1, q.2.2.2} have four points and two distinct blocks share at most
-- one point. Their sets of ordered pairs of distinct points are therefore disjoint, which gives
-- 12 |Q| <= |S| (|S| - 1); the blocks through a point p, with p removed, are disjoint 3-sets in
-- S - {p}, which gives 3 deg(p) <= |S| - 1; double counting gives the degree sums, and the
-- Cauchy-Schwarz inequality gives 16 |Q|^2 <= |S| times the sum of the squared degrees.

namespace OMAStepE101Blocks

open Finset

/-- Double counting of incidences between points and blocks. -/
theorem sum_card_filter_mem {α ι : Type*} [DecidableEq α] (S : Finset α) (I : Finset ι)
    (γ : ι → Finset α) (h : ∀ i ∈ I, γ i ⊆ S) :
    ∑ p ∈ S, (I.filter (fun i => p ∈ γ i)).card = ∑ i ∈ I, (γ i).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (h i hi)]

/-- Counting in a family of four-point blocks, any two of which share at most one point. -/
theorem blocks {α ι : Type*} [DecidableEq α] (S : Finset α) (I : Finset ι) (β : ι → Finset α)
    (hsub : ∀ i ∈ I, β i ⊆ S) (hcard : ∀ i ∈ I, (β i).card = 4)
    (hlin : ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (β i ∩ β j).card → i = j) :
    12 * I.card ≤ S.card * (S.card - 1) ∧
    (∀ p ∈ S, 3 * (I.filter (fun i => p ∈ β i)).card ≤ S.card - 1) ∧
    (∑ p ∈ S, (I.filter (fun i => p ∈ β i)).card = 4 * I.card) ∧
    16 * I.card ^ 2 ≤ S.card * ∑ p ∈ S, (I.filter (fun i => p ∈ β i)).card ^ 2 := by
  have hpair : ∀ i ∈ I, ∀ j ∈ I, ∀ x y : α, x ≠ y → x ∈ β i → y ∈ β i → x ∈ β j →
      y ∈ β j → i = j := by
    intro i hi j hj x y hxy hxi hyi hxj hyj
    apply hlin i hi j hj
    have hsub2 : ({x, y} : Finset α) ⊆ β i ∩ β j := by
      intro z hz
      rcases mem_insert.mp hz with h | h
      · rw [h]
        exact mem_inter.mpr ⟨hxi, hxj⟩
      · rw [mem_singleton.mp h]
        exact mem_inter.mpr ⟨hyi, hyj⟩
    calc 2 = ({x, y} : Finset α).card := (card_pair hxy).symm
      _ ≤ _ := card_le_card hsub2
  have hsum : ∑ p ∈ S, (I.filter (fun i => p ∈ β i)).card = 4 * I.card := by
    rw [sum_card_filter_mem S I β hsub, sum_congr rfl hcard, sum_const,
      smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, hsum, ?_⟩
  · have hdisj : (I : Set ι).PairwiseDisjoint (fun i => (β i).offDiag) := by
      intro i hi j hj hij
      rw [Function.onFun, disjoint_left]
      intro xy hxy hxy'
      rw [mem_offDiag] at hxy hxy'
      exact hij (hpair i hi j hj xy.1 xy.2 hxy.2.2 hxy.1 hxy.2.1 hxy'.1 hxy'.2.1)
    have hU : I.biUnion (fun i => (β i).offDiag) ⊆ S.offDiag := by
      intro xy hxy
      obtain ⟨i, hi, hxy⟩ := mem_biUnion.mp hxy
      rw [mem_offDiag] at hxy ⊢
      exact ⟨hsub i hi hxy.1, hsub i hi hxy.2.1, hxy.2.2⟩
    have h1 := card_le_card hU
    rw [card_biUnion hdisj, offDiag_card] at h1
    have h12 : ∑ i ∈ I, (β i).offDiag.card = ∑ i ∈ I, 12 :=
      sum_congr rfl fun i hi => by rw [offDiag_card, hcard i hi]
    rw [h12, sum_const, smul_eq_mul] at h1
    calc 12 * I.card = I.card * 12 := mul_comm _ _
      _ ≤ S.card * S.card - S.card := h1
      _ = S.card * (S.card - 1) := (Nat.mul_sub_one _ _).symm
  · intro p hp
    set J := I.filter (fun i => p ∈ β i) with hJ
    have hdisj : (J : Set ι).PairwiseDisjoint (fun i => (β i).erase p) := by
      intro i hi j hj hij
      rw [Function.onFun, disjoint_left]
      intro x hxi hxj
      obtain ⟨hiI, hpi⟩ := mem_filter.mp (mem_coe.mp hi)
      obtain ⟨hjI, hpj⟩ := mem_filter.mp (mem_coe.mp hj)
      obtain ⟨hxp, hxi'⟩ := mem_erase.mp hxi
      obtain ⟨_, hxj'⟩ := mem_erase.mp hxj
      exact hij (hpair i hiI j hjI x p hxp hxi' hpi hxj' hpj)
    have hU : J.biUnion (fun i => (β i).erase p) ⊆ S.erase p := by
      intro x hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      obtain ⟨hxp, hxi⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨hxp, hsub i (mem_filter.mp hi).1 hxi⟩
    have h1 := card_le_card hU
    rw [card_biUnion hdisj, card_erase_of_mem hp] at h1
    have h3 : ∑ i ∈ J, ((β i).erase p).card = ∑ i ∈ J, 3 := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hiI, hpi⟩ := mem_filter.mp hi
      rw [card_erase_of_mem hpi, hcard i hiI]
    rw [h3, sum_const, smul_eq_mul] at h1
    rw [mul_comm]
    exact h1
  · have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p => (I.filter (fun i => p ∈ β i)).card)
    rw [hsum] at hcs
    calc 16 * I.card ^ 2 = (4 * I.card) ^ 2 := by ring
      _ ≤ _ := hcs

end OMAStepE101Blocks

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1.H1 := by
  intro S Q hQ hlin
  have hcard4 : ∀ q ∈ Q, ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2))).card
      = 4 := by
    intro q hq
    obtain ⟨_, _, _, _, h12, h13, h14, h23, h24, h34⟩ := hQ q hq
    have ha : q.1 ∉ ({q.2.1, q.2.2.1, q.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨h12, h13, h14⟩
    have hb : q.2.1 ∉ ({q.2.2.1, q.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨h23, h24⟩
    rw [card_insert_of_notMem ha, card_insert_of_notMem hb, card_pair h34]
  have hsub4 : ∀ q ∈ Q, ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
    intro q hq x hx
    obtain ⟨h1, h2, h3, h4, _⟩ := hQ q hq
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  obtain ⟨hA, hB, _, hD⟩ := OMAStepE101Blocks.blocks S Q
    (fun q => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (EuclideanSpace ℝ (Fin 2))))
    hsub4 hcard4 hlin
  have hfilt : ∀ p, Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
      Q.filter (fun q => p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} :
        Finset (EuclideanSpace ℝ (Fin 2)))) := by
    intro p
    refine filter_congr fun q _ => ?_
    simp only [mem_insert, mem_singleton]
  have hhalf : ∀ (f g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ q ∈ Q, f q ∈ S ∧ g q ∈ S ∧ f q ≠ g q) →
      ∑ p ∈ S, (Q.filter (fun q => p = f q ∨ p = g q)).card = 2 * Q.card := by
    intro f g hfg
    have hc : ∀ p ∈ S, (Q.filter (fun q => p = f q ∨ p = g q)).card =
        (Q.filter (fun q => p ∈ ({f q, g q} : Finset (EuclideanSpace ℝ (Fin 2))))).card := by
      intro p _
      congr 1
      refine filter_congr fun q _ => ?_
      simp only [mem_insert, mem_singleton]
    rw [sum_congr rfl hc, OMAStepE101Blocks.sum_card_filter_mem S Q
      (fun q => ({f q, g q} : Finset (EuclideanSpace ℝ (Fin 2)))) ?_]
    · rw [sum_congr rfl (fun q hq => card_pair (hfg q hq).2.2), sum_const,
        smul_eq_mul, mul_comm]
    · intro q hq x hx
      rcases mem_insert.mp hx with h | h
      · rw [h]
        exact (hfg q hq).1
      · rw [mem_singleton.mp h]
        exact (hfg q hq).2.1
  refine ⟨hA, fun p hp => ?_, ?_, ?_, ?_⟩
  · rw [hfilt p]
    exact hB p hp
  · exact hhalf (fun q => q.1) (fun q => q.2.2.2) fun q hq =>
      ⟨(hQ q hq).1, (hQ q hq).2.2.2.1, (hQ q hq).2.2.2.2.2.2.1⟩
  · exact hhalf (fun q => q.2.1) (fun q => q.2.2.1) fun q hq =>
      ⟨(hQ q hq).2.1, (hQ q hq).2.2.1, (hQ q hq).2.2.2.2.2.2.2.1⟩
  · rw [sum_congr rfl (fun p _ => by rw [hfilt p])]
    exact hD
