import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1.H1
-- Credit: @dogaozden
-- Two marked points from disjoint classes determine a rainbow line, so the line count is at most
-- each product of two class sizes; AM-GM over the four classes gives 16 * A' <= |S|^2.

open EuclideanGeometry
open scoped Classical

theorem oc16_line_rep {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := h
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

theorem oc16_pt {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (W.filter (fun p => p ∈ L)).card = 1) : ∃ x, x ∈ W ∧ x ∈ L := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hmem : x ∈ W.filter (fun p => p ∈ L) := by rw [hx]; exact Finset.mem_singleton_self x
  exact ⟨x, (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩

theorem oc16_pair {S Wa Wb : Finset ℝ²} (hd : Disjoint Wa Wb)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (Wa.filter (fun p => p ∈ L)).card = 1 ∧ (Wb.filter (fun p => p ∈ L)).card = 1) :
    A.card ≤ Wa.card * Wb.card := by
  have ha : ∀ L ∈ A, ∃ x, x ∈ Wa ∧ x ∈ L := fun L hL => oc16_pt (hA L hL).2.1
  have hb : ∀ L ∈ A, ∃ x, x ∈ Wb ∧ x ∈ L := fun L hL => oc16_pt (hA L hL).2.2
  choose! fa hfa using ha
  choose! fb hfb using hb
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun L => (fa L, fb L))
  · intro L hL
    exact Finset.mem_product.mpr ⟨(hfa L hL).1, (hfb L hL).1⟩
  · intro L hL L' hL' he
    have hL0 : L ∈ A := hL
    have hL0' : L' ∈ A := hL'
    simp only [Prod.mk.injEq] at he
    have hne : fa L ≠ fb L := by
      intro h
      exact Finset.disjoint_left.mp hd (hfa L hL0).1 (h ▸ (hfb L hL0).1)
    have e1 := oc16_line_rep (hA L hL0).1 (hfa L hL0).2 (hfb L hL0).2 hne
    have e2 := oc16_line_rep (hA L' hL0').1 (hfa L' hL0').2 (hfb L' hL0').2 (he.1 ▸ he.2 ▸ hne)
    rw [← e1, ← e2, he.1, he.2]

theorem oc16_arith (A a b c d s : ℕ) (hab : A ≤ a * b) (hcd : A ≤ c * d)
    (hs : a + b + c + d ≤ s) : 16 * A ≤ s ^ 2 := by
  have h1 : A * A ≤ (a * b) * (c * d) := Nat.mul_le_mul hab hcd
  have h2 : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have : (4 * (a * b) : ℤ) ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast this
  have h2' : 4 * (c * d) ≤ (c + d) * (c + d) := by
    have : (4 * (c * d) : ℤ) ≤ (c + d) * (c + d) := by nlinarith [sq_nonneg ((c : ℤ) - d)]
    exact_mod_cast this
  have h3 : (4 * A) * (4 * A) ≤ ((a + b) * (c + d)) * ((a + b) * (c + d)) := by
    nlinarith [Nat.mul_le_mul h2 h2']
  have h4 : 4 * A ≤ (a + b) * (c + d) := Nat.mul_self_le_mul_self_iff.mp h3
  have h5 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) * (a + b + c + d) := by
    have : (4 * ((a + b) * (c + d)) : ℤ) ≤ (a + b + c + d) * (a + b + c + d) := by
      nlinarith [sq_nonneg ((a : ℤ) + b - c - d)]
    exact_mod_cast this
  have h6 : (a + b + c + d) * (a + b + c + d) ≤ s * s := Nat.mul_le_mul hs hs
  rw [sq]
  nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H1 := by
  intro S W0 W1 W2 W3 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 A' hA
  have p01 := oc16_pair d01 A' (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.1⟩)
  have p23 := oc16_pair d23 A' (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1, (hA L hL).2.2.2.2⟩)
  have hu : (W0 ∪ W1 ∪ W2 ∪ W3).card = W0.card + W1.card + W2.card + W3.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · exact d01
    · exact Finset.disjoint_union_left.mpr ⟨d02, d12⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have hsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3
  have hle := Finset.card_le_card hsub
  rw [hu] at hle
  exact oc16_arith A'.card W0.card W1.card W2.card W3.card S.card p01 p23 hle
