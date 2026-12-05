import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Take c' = c^2 / 2 and N >= (8 c + 24) / c^2. Every w in W2 is the third coordinate of at least c |V| quadruples
of Q, whose first coordinates are distinct points of V0; at most four of them lie on line[u, v] (no five points of V
are collinear). Double counting the pairs (z, w), z in V0 off line[u, v] a first coordinate for w in W2, gives one z
with at least c (c |V| - 4) partners w. Removing the at most 12 partners on the three lines line[u, v], line[u, z],
line[v, z] leaves at least c^2 |V| - 4 c - 12 >= (c^2 / 2) |V| of them. -/

namespace OMA101Focus

open EuclideanGeometry
open scoped Classical

lemma line_collinear (a b : ℝ²) : Collinear ℝ ((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hp
  exact ⟨t, AffineMap.lineMap_apply _ _ _⟩

lemma line_le_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²)) (a b : ℝ²) :
    (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (V.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hZS : (Z : Set ℝ²) ⊆ (V : Set ℝ²) :=
    Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ V))
  have hZcol : Collinear ℝ (Z : Set ℝ²) :=
    (line_collinear a b).subset (fun p hp => (Finset.mem_filter.mp (hZsub hp)).2)
  exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol

end OMA101Focus

open EuclideanGeometry OMA101Focus in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.H1 := by
  intro c hc
  refine ⟨c ^ 2 / 2, by positivity, ⌈(8 * c + 24) / c ^ 2⌉₊, ?_⟩
  intro V V0 V1 V2 V3 hN hnc h0 h1 h2 h3 Q hQ hinj u hu v hv huv W2 hW2 hW2card hW
  have hc2 : 0 < c ^ 2 := by positivity
  have hn : 8 * c + 24 ≤ c ^ 2 * (V.card : ℝ) := by
    have ha : (8 * c + 24) / c ^ 2 ≤ (⌈(8 * c + 24) / c ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hb : ((⌈(8 * c + 24) / c ^ 2⌉₊ : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hN
    have hd := ha.trans hb
    rw [div_le_iff₀ hc2] at hd
    linarith
  have hn0 : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  have hcn : 8 ≤ c * (V.card : ℝ) := by nlinarith
  -- first coordinates available for w
  let Zf : ℝ² → Finset ℝ² := fun w => (Q.filter (fun q => q.2.2.1 = w)).image (fun q => q.1)
  let Z0 : Finset ℝ² := V0.filter (fun z => z ∉ line[ℝ, u, v])
  have hZfV0 : ∀ w, Zf w ⊆ V0 := by
    intro w z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    exact (hQ q (Finset.mem_filter.mp hq).1).1
  have hZfcard : ∀ w ∈ W2, c * (V.card : ℝ) ≤ ((Zf w).card : ℝ) := by
    intro w hw
    have hcard : (Zf w).card = (Q.filter (fun q => q.2.2.1 = w)).card := by
      apply Finset.card_image_of_injOn
      intro q hq r hr hqr
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
      exact hinj q hq'.1 r hr'.1 hqr (hq'.2.trans hr'.2.symm)
    rw [hcard]
    exact (hW w hw).2.2
  have hA : ∀ w ∈ W2, c * (V.card : ℝ) - 4 ≤ ((Z0.filter (fun z => z ∈ Zf w)).card : ℝ) := by
    intro w hw
    have hsub : Zf w ⊆ Z0.filter (fun z => z ∈ Zf w) ∪ V.filter (fun p => p ∈ line[ℝ, u, v]) := by
      intro z hz
      by_cases hzl : z ∈ line[ℝ, u, v]
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h0 (hZfV0 w hz), hzl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hZfV0 w hz, hzl⟩, hz⟩)
    have hle : (Zf w).card ≤ (Z0.filter (fun z => z ∈ Zf w)).card + 4 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (line_le_four hnc u v) _))
    have hle' : ((Zf w).card : ℝ) ≤ ((Z0.filter (fun z => z ∈ Zf w)).card : ℝ) + 4 := by
      exact_mod_cast hle
    linarith [hZfcard w hw]
  have hdc : ∑ w ∈ W2, (Z0.filter (fun z => z ∈ Zf w)).card =
      ∑ z ∈ Z0, (W2.filter (fun w => z ∈ Zf w)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun w z => z ∈ Zf w)
  have hW2pos : 0 < W2.card := by
    have : (0 : ℝ) < (W2.card : ℝ) := by linarith
    exact_mod_cast this
  have hZ0ne : Z0.Nonempty := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hW2pos
    have hpos : (0 : ℝ) < ((Z0.filter (fun z => z ∈ Zf w)).card : ℝ) := by linarith [hA w hw]
    have hpos' : 0 < (Z0.filter (fun z => z ∈ Zf w)).card := by exact_mod_cast hpos
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos'
    exact ⟨z, (Finset.mem_filter.mp hz).1⟩
  have hZ0le : (Z0.card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans h0)
  have hsum : ∑ _z ∈ Z0, c * (c * (V.card : ℝ) - 4) ≤
      ∑ z ∈ Z0, ((W2.filter (fun w => z ∈ Zf w)).card : ℝ) := by
    have e1 : ∑ z ∈ Z0, ((W2.filter (fun w => z ∈ Zf w)).card : ℝ) =
        ∑ w ∈ W2, ((Z0.filter (fun z => z ∈ Zf w)).card : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hdc
      push_cast at this
      exact this.symm
    have e2 : ∑ _w ∈ W2, (c * (V.card : ℝ) - 4) ≤
        ∑ w ∈ W2, ((Z0.filter (fun z => z ∈ Zf w)).card : ℝ) := Finset.sum_le_sum hA
    rw [Finset.sum_const, nsmul_eq_mul] at e2
    rw [Finset.sum_const, nsmul_eq_mul, e1]
    have h4 : 0 ≤ c * (V.card : ℝ) - 4 := by linarith
    have e3 : c * (V.card : ℝ) * (c * (V.card : ℝ) - 4) ≤
        (W2.card : ℝ) * (c * (V.card : ℝ) - 4) := mul_le_mul_of_nonneg_right hW2card h4
    have e4 : (Z0.card : ℝ) * (c * (c * (V.card : ℝ) - 4)) ≤
        (V.card : ℝ) * (c * (c * (V.card : ℝ) - 4)) :=
      mul_le_mul_of_nonneg_right hZ0le (mul_nonneg hc.le h4)
    nlinarith
  obtain ⟨z, hzZ0, hz⟩ := Finset.exists_le_of_sum_le hZ0ne hsum
  obtain ⟨hzV0, hzl⟩ := Finset.mem_filter.mp hzZ0
  refine ⟨z, hzV0, hzl, (W2.filter (fun w => z ∈ Zf w)).filter (fun w =>
    w ∉ line[ℝ, u, v] ∧ w ∉ line[ℝ, u, z] ∧ w ∉ line[ℝ, v, z]),
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · have hsub : W2.filter (fun w => z ∈ Zf w) ⊆
        (W2.filter (fun w => z ∈ Zf w)).filter (fun w =>
          w ∉ line[ℝ, u, v] ∧ w ∉ line[ℝ, u, z] ∧ w ∉ line[ℝ, v, z]) ∪
        (V.filter (fun p => p ∈ line[ℝ, u, v]) ∪ (V.filter (fun p => p ∈ line[ℝ, u, z]) ∪
          V.filter (fun p => p ∈ line[ℝ, v, z]))) := by
      intro w hw
      have hwV : w ∈ V := h2 (hW2 (Finset.mem_filter.mp hw).1)
      by_cases g1 : w ∈ line[ℝ, u, v]
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwV, g1⟩))
      · by_cases g2 : w ∈ line[ℝ, u, z]
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwV, g2⟩)))
        · by_cases g3 : w ∈ line[ℝ, v, z]
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwV, g3⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, g1, g2, g3⟩)
    have hle : (W2.filter (fun w => z ∈ Zf w)).card ≤
        ((W2.filter (fun w => z ∈ Zf w)).filter (fun w =>
          w ∉ line[ℝ, u, v] ∧ w ∉ line[ℝ, u, z] ∧ w ∉ line[ℝ, v, z])).card + 12 := by
      have e1 := Finset.card_le_card hsub
      have e2 := Finset.card_union_le
        ((W2.filter (fun w => z ∈ Zf w)).filter (fun w =>
          w ∉ line[ℝ, u, v] ∧ w ∉ line[ℝ, u, z] ∧ w ∉ line[ℝ, v, z]))
        (V.filter (fun p => p ∈ line[ℝ, u, v]) ∪ (V.filter (fun p => p ∈ line[ℝ, u, z]) ∪
          V.filter (fun p => p ∈ line[ℝ, v, z])))
      have e3 := Finset.card_union_le (V.filter (fun p => p ∈ line[ℝ, u, v]))
        (V.filter (fun p => p ∈ line[ℝ, u, z]) ∪ V.filter (fun p => p ∈ line[ℝ, v, z]))
      have e4 := Finset.card_union_le (V.filter (fun p => p ∈ line[ℝ, u, z]))
        (V.filter (fun p => p ∈ line[ℝ, v, z]))
      have f1 := line_le_four hnc u v
      have f2 := line_le_four hnc u z
      have f3 := line_le_four hnc v z
      omega
    have hle' : ((W2.filter (fun w => z ∈ Zf w)).card : ℝ) ≤
        (((W2.filter (fun w => z ∈ Zf w)).filter (fun w =>
          w ∉ line[ℝ, u, v] ∧ w ∉ line[ℝ, u, z] ∧ w ∉ line[ℝ, v, z])).card : ℝ) + 12 := by
      exact_mod_cast hle
    nlinarith
  · intro w hw
    obtain ⟨hw1, g1, g2, g3⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwW2, hzw⟩ := Finset.mem_filter.mp hw1
    refine ⟨g1, g2, g3, (hW w hwW2).1, (hW w hwW2).2.1, ?_⟩
    obtain ⟨q, hq, hqz⟩ := Finset.mem_image.mp hzw
    obtain ⟨hqQ, hqw⟩ := Finset.mem_filter.mp hq
    exact ⟨q, hqQ, hqz, hqw⟩
