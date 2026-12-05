import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1

namespace Erdos101R1H2H1

open EuclideanGeometry Finset
open scoped Classical

private lemma eq_affineSpan_of_mem {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    affineSpan ℝ ({p, q} : Set ℝ²) = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hle : affineSpan ℝ ({p, q} : Set ℝ²) ≤ affineSpan ℝ ({a, b} : Set ℝ²) := by
    rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact hp
    · exact hq
  have hdir_le : (affineSpan ℝ ({p, q} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have h1 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have h2 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hdir_eq : (affineSpan ℝ ({p, q} : Set ℝ²)).direction =
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (h1.trans h2.symm)
  exact (AffineSubspace.eq_iff_direction_eq_of_mem
    (subset_affineSpan ℝ _ (Set.mem_insert p _)) hp).mpr hdir_eq

private lemma card_le_mul_of_disjoint {S U V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hUV : Disjoint U V)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧
      (V.filter (fun p => p ∈ L)).card = 1) :
    B.card ≤ U.card * V.card := by
  have hex : ∀ L ∈ B, ∃ pq ∈ U ×ˢ V, pq.1 ∈ L ∧ pq.2 ∈ L := by
    intro L hL
    obtain ⟨_, hu, hv⟩ := hB L hL
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hu
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hv
    have hp' : p ∈ U.filter (fun x => x ∈ L) := by rw [hp]; exact Finset.mem_singleton_self p
    have hq' : q ∈ V.filter (fun x => x ∈ L) := by rw [hq]; exact Finset.mem_singleton_self q
    obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hqV, hqL⟩ := Finset.mem_filter.mp hq'
    exact ⟨(p, q), Finset.mem_product.mpr ⟨hpU, hqV⟩, hpL, hqL⟩
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ B then (hex L h).choose else (0, 0)
  have hf_mem : ∀ L ∈ B, f L ∈ U ×ˢ V := by
    intro L hL
    simp only [f, dif_pos hL]
    exact (hex L hL).choose_spec.1
  have hf_inj : Set.InjOn f B := by
    intro L1 hL1 L2 hL2 heq
    rw [Finset.mem_coe] at hL1 hL2
    have h1 := (hex L1 hL1).choose_spec
    have h2 := (hex L2 hL2).choose_spec
    simp only [f, dif_pos hL1, dif_pos hL2] at heq
    set pq := (hex L1 hL1).choose
    have hpU : pq.1 ∈ U := (Finset.mem_product.mp h1.1).1
    have hqV : pq.2 ∈ V := (Finset.mem_product.mp h1.1).2
    have hpq : pq.1 ≠ pq.2 := fun h => Finset.disjoint_left.mp hUV hpU (h ▸ hqV)
    have hL1eq : affineSpan ℝ ({pq.1, pq.2} : Set ℝ²) = L1 :=
      eq_affineSpan_of_mem (hB L1 hL1).1 h1.2.1 h1.2.2 hpq
    have hL2eq : affineSpan ℝ ({pq.1, pq.2} : Set ℝ²) = L2 :=
      eq_affineSpan_of_mem (hB L2 hL2).1 (by rw [heq]; exact h2.2.1)
        (by rw [heq]; exact h2.2.2) hpq
    exact hL1eq.symm.trans hL2eq
  have hle : B.card ≤ (U ×ˢ V).card :=
    Finset.card_le_card_of_injOn f (fun L hL => hf_mem L hL) hf_inj
  simpa [Finset.card_product] using hle

end Erdos101R1H2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H1 := by
  intro S W0 W1 W2 W3 hW0 hW1 hW2 hW3 d01 d02 d03 d12 d13 d23 B hB
  have hB01 : B.card ≤ W0.card * W1.card :=
    Erdos101R1H2H1.card_le_mul_of_disjoint d01
      (fun L hL => ⟨(hB L hL).1, (hB L hL).2.1, (hB L hL).2.2.1⟩)
  have hB23 : B.card ≤ W2.card * W3.card :=
    Erdos101R1H2H1.card_le_mul_of_disjoint d23
      (fun L hL => ⟨(hB L hL).1, (hB L hL).2.2.2.1, (hB L hL).2.2.2.2⟩)
  have hUsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3
  have hd01_2 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
  have hd012_3 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have hsum : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    have hcard := Finset.card_le_card hUsub
    rw [Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
      Finset.card_union_of_disjoint d01] at hcard
    exact hcard
  have h01 : 4 * (W0.card * W1.card) ≤ (W0.card + W1.card) ^ 2 := by
    have h01z : (4 : ℤ) * (W0.card * W1.card) ≤ ((W0.card : ℤ) + W1.card) ^ 2 := by
      nlinarith [sq_nonneg ((W0.card : ℤ) - W1.card)]
    exact_mod_cast h01z
  have h23 : 4 * (W2.card * W3.card) ≤ (W2.card + W3.card) ^ 2 := by
    have h23z : (4 : ℤ) * (W2.card * W3.card) ≤ ((W2.card : ℤ) + W3.card) ^ 2 := by
      nlinarith [sq_nonneg ((W2.card : ℤ) - W3.card)]
    exact_mod_cast h23z
  rcases le_total (W0.card + W1.card) (W2.card + W3.card) with hle | hle
  · have h2 : 2 * (W0.card + W1.card) ≤ S.card := by omega
    have hsq : (2 * (W0.card + W1.card)) ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left h2 2
    nlinarith
  · have h2 : 2 * (W2.card + W3.card) ≤ S.card := by omega
    have hsq : (2 * (W2.card + W3.card)) ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left h2 2
    nlinarith
