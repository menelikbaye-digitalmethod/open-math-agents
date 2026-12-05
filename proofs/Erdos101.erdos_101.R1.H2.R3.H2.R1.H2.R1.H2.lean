import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1
-- Credit: @alecsadl3r-eng

open EuclideanGeometry
open scoped Classical

namespace W3Aux

lemma line_eq_of_two_pts {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq)

lemma card_filter_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 := h.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at h2
  exact h2

lemma card_mul_le_of_disjoint {α β : Type*} (A : Finset α) (F : α → Finset β)
    (U : Finset β) (c : ℕ) (hc : ∀ a ∈ A, (F a).card = c) (hsub : ∀ a ∈ A, F a ⊆ U)
    (hdis : ∀ a ∈ A, ∀ b ∈ A, ∀ x, x ∈ F a → x ∈ F b → a = b) : c * A.card ≤ U.card := by
  have h1 : (A.biUnion F).card = ∑ a ∈ A, (F a).card := by
    apply Finset.card_biUnion
    intro a ha b hb hab
    show Disjoint (F a) (F b)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hab (hdis a (by simpa using ha) b (by simpa using hb) x hx hx')
  calc c * A.card = ∑ a ∈ A, (F a).card := by
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion F).card := h1.symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

lemma mem_line_of_form (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) {p q r : ℝ²} (hpq : p ≠ q)
    (h1 : a * p 0 + b * p 1 = a * q 0 + b * q 1)
    (h2 : a * r 0 + b * r 1 = a * p 0 + b * p 1) : r ∈ line[ℝ, p, q] := by
  have hd : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hpq
    ext i
    fin_cases i
    · simp; linarith [hcon.1]
    · simp; linarith [hcon.2]
  have hcross : (r 0 - p 0) * (q 1 - p 1) = (r 1 - p 1) * (q 0 - p 0) := by
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (q 1 - p 1) * h2 + (r 1 - p 1) * h1
    · apply mul_left_cancel₀ hb
      linear_combination (-(q 0 - p 0)) * h2 - (r 0 - p 0) * h1
  have key : ∃ t : ℝ, r 0 = p 0 + t * (q 0 - p 0) ∧ r 1 = p 1 + t * (q 1 - p 1) := by
    rcases hd with h0 | h1'
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_, ?_⟩
      · field_simp; ring
      · field_simp; linear_combination (-1 : ℝ) * hcross
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_, ?_⟩
      · field_simp; linear_combination hcross
      · field_simp; ring
  obtain ⟨t, ht0, ht1⟩ := key
  have hr : r = AffineMap.lineMap p q t := by
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]; linarith
    · simp [AffineMap.lineMap_apply]; linarith
  rw [hr]
  exact AffineMap.lineMap_mem_affineSpan_pair t p q

lemma form_const_on_line (a b : ℝ) {p q r : ℝ²}
    (h1 : a * p 0 + b * p 1 = a * q 0 + b * q 1) (hr : r ∈ line[ℝ, p, q]) :
    a * r 0 + b * r 1 = a * p 0 + b * p 1 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  simp [AffineMap.lineMap_apply]
  linear_combination (-t) * h1

lemma parallel_eq (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    (hL1 : ∃ p ∈ L1, ∃ q ∈ L1, p ≠ q ∧ a * p 0 + b * p 1 = a * q 0 + b * q 1)
    (hL2 : ∃ p ∈ L2, ∃ q ∈ L2, p ≠ q ∧ a * p 0 + b * p 1 = a * q 0 + b * q 1)
    {r : ℝ²} (hr1 : r ∈ L1) (hr2 : r ∈ L2) : L1 = L2 := by
  obtain ⟨p1, hp1, q1, hq1, hne1, hf1⟩ := hL1
  obtain ⟨p2, hp2, q2, hq2, hne2, hf2⟩ := hL2
  have e1 : line[ℝ, p1, q1] = L1 := by
    rcases h1.1 with ⟨x, _, y, _, _, rfl⟩
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hne1
  have e2 : line[ℝ, p2, q2] = L2 := by
    rcases h2.1 with ⟨x, _, y, _, _, rfl⟩
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hne2
  have c1 := form_const_on_line a b hf1 (e1 ▸ hr1)
  have c2 := form_const_on_line a b hf2 (e2 ▸ hr2)
  have m1 : p1 ∈ line[ℝ, p2, q2] := mem_line_of_form a b hab hne2 hf2 (by linarith)
  have m2 : q1 ∈ line[ℝ, p2, q2] := mem_line_of_form a b hab hne2 hf2 (by linarith)
  rw [e2] at m1 m2
  exact line_eq_of_two_pts h1 h2 hne1 hp1 hq1 m1 m2

theorem parallel_cap (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (S : Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (P : AffineSubspace ℝ ℝ² → Prop)
    [DecidablePred P]
    (hP : ∀ L, P L → ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ a * p 0 + b * p 1 = a * q 0 + b * q 1) :
    4 * (A.filter P).card ≤ S.card := by
  apply card_mul_le_of_disjoint (A.filter P) (fun L => S.filter (fun p => p ∈ L))
  · intro L hL
    exact card_filter_four (hA L (Finset.mem_filter.mp hL).1)
  · intro L _
    exact Finset.filter_subset _ _
  · intro L1 h1 L2 h2 x hx hx'
    rw [Finset.mem_filter] at h1 h2 hx hx'
    exact parallel_eq a b hab (hA L1 h1.1) (hA L2 h2.1) (hP L1 h1.2) (hP L2 h2.2) hx.2 hx'.2

end W3Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro S A hA
  exact W3Aux.parallel_cap 1 (-1) (Or.inl one_ne_zero) S A hA _
    (by rintro L ⟨p, _, q, _, hp, hq, hne, h⟩; exact ⟨p, hp, q, hq, hne, by linarith⟩)
