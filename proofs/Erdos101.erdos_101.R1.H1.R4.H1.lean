import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4
import Mathlib

/-! Standard-frame normalization for four-point lines, step R4.H1 of Erdős 101.
The focal triangle counting proof is by @DPS0340, from upstream PR 42364 at
245a7dbdd0116cdf01783e1b1a46824b0e51ca12. The affine normalization and
transport of the marked pencils are by @ashwal. -/

namespace FocalTriangle

open EuclideanGeometry
open scoped Classical Finset

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma at_most_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨U, hUsub, hU5⟩ := Finset.exists_subset_card_eq h5
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset _ S)))
    U.finite_toSet (by simpa using hU5)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hUsub hp)).2
  exact ⟨u, hu.symm⟩

private lemma not_collinear_of_not_mem_line {q1 q2 q3 : ℝ²} (hq12 : q1 ≠ q2)
    (hq3 : q3 ∉ line[ℝ, q1, q2]) : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p0, v, hv⟩ := hcol
  obtain ⟨r1, hr1⟩ := hv q1 (by simp)
  obtain ⟨r2, hr2⟩ := hv q2 (by simp)
  obtain ⟨r3, hr3⟩ := hv q3 (by simp)
  have hr12 : r1 ≠ r2 := by
    intro h; apply hq12; rw [hr1, hr2, h]
  apply hq3
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(r3 - r1) / (r2 - r1), ?_⟩
  rw [AffineMap.lineMap_apply_module, hr1, hr2, hr3]
  have hd : r2 - r1 ≠ 0 := sub_ne_zero.mpr hr12.symm
  simp only [vadd_eq_add]
  have hsmul : (1 - (r3 - r1) / (r2 - r1)) • (r1 • v + p0) +
      ((r3 - r1) / (r2 - r1)) • (r2 • v + p0) =
      ((1 - (r3 - r1) / (r2 - r1)) * r1 + ((r3 - r1) / (r2 - r1)) * r2) • v +
      ((1 - (r3 - r1) / (r2 - r1)) + ((r3 - r1) / (r2 - r1))) • p0 := by
    module
  rw [hsmul]
  have hc1 : (1 - (r3 - r1) / (r2 - r1)) * r1 + ((r3 - r1) / (r2 - r1)) * r2 = r3 := by
    field_simp [hd]; ring
  have hc2 : (1 - (r3 - r1) / (r2 - r1)) + ((r3 - r1) / (r2 - r1)) = 1 := by ring
  rw [hc1, hc2, one_smul]

private lemma not_mem_line_swap {p q1 q2 : ℝ²} (hpq1 : p ≠ q1)
    (hq2 : q2 ∉ line[ℝ, p, q1]) : p ∉ line[ℝ, q1, q2] := by
  intro hpL
  have hq12 : q1 ≠ q2 := by
    intro h; apply hq2; rw [← h]; exact right_mem_affineSpan_pair ℝ p q1
  have heq : line[ℝ, p, q1] = line[ℝ, q1, q2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hpL (left_mem_affineSpan_pair ℝ q1 q2) hpq1
  apply hq2
  rw [heq]
  exact right_mem_affineSpan_pair ℝ q1 q2

theorem h1 :
    ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
        τ * S.card ≤ T.card →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ q1 q2 q3 : ℝ², q1 ∈ S ∧ q2 ∈ S ∧ q3 ∈ S ∧
          ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) ∧
          ∃ W : Finset ℝ², W ⊆ T ∧ η * S.card ≤ W.card ∧
            ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
              line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
              line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
              line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  intro τ hτ
  let η : ℝ := τ ^ 4
  let N : ℕ := Nat.ceil (12 / τ) + 1
  refine ⟨η, by dsimp [η]; positivity, N, ?_⟩
  intro S T hSN hTS hcap hTcard hdeg
  have hN_ge : 12 ≤ τ * (S.card : ℝ) := by
    have h1 : 12 / τ ≤ (N : ℝ) := by
      have := Nat.le_ceil (12 / τ)
      dsimp only [N]
      push_cast
      linarith
    have h2 : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSN
    have h3 : 12 / τ ≤ (S.card : ℝ) := h1.trans h2
    have h4 := (div_le_iff₀ hτ).mp h3
    linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by nlinarith
  -- Neighborhood Np(p) = {q ∈ S | q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 S}
  let Np (p : ℝ²) : Finset ℝ² :=
    S.filter (fun q => q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hNp_card : ∀ p ∈ T, 3 * τ * (S.card : ℝ) ≤ ((Np p).card : ℝ) := by
    intro p hpT
    obtain ⟨Ap, hAp_card, hAp⟩ := hdeg p hpT
    let others (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun q => q ∈ L)).erase p
    have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
      intro L₁ hL₁ L₂ hL₂ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      have hq2' := (Finset.mem_erase.mp hq2).2
      have h1 := line_through (hAp L₁ hL₁).2 (hAp L₁ hL₁).1 (Finset.mem_filter.mp hq1').2 hqp.symm
      have h2 := line_through (hAp L₂ hL₂).2 (hAp L₂ hL₂).1 (Finset.mem_filter.mp hq2').2 hqp.symm
      exact hne (h1.symm.trans h2)
    have hcard3 : ∀ L ∈ Ap, (others L).card = 3 := by
      intro L hL
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTS hpT, (hAp L hL).1⟩),
        four_points (hAp L hL).2]
    have hsub : Ap.biUnion others ⊆ Np p := by
      intro q hq
      obtain ⟨L, hLA, hqO⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqflt⟩ := Finset.mem_erase.mp hqO
      obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hqflt
      refine Finset.mem_filter.mpr ⟨hqS, hqp, ?_⟩
      rw [line_through (hAp L hLA).2 hqL (hAp L hLA).1 hqp]
      exact (hAp L hLA).2
    have hle_nat : 3 * Ap.card ≤ (Np p).card := by
      calc 3 * Ap.card
          = ∑ L ∈ Ap, (others L).card := by rw [Finset.sum_congr rfl hcard3]; simp [mul_comm]
        _ = (Ap.biUnion others).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Np p).card := Finset.card_le_card hsub
    have hle_real : 3 * (Ap.card : ℝ) ≤ ((Np p).card : ℝ) := by exact_mod_cast hle_nat
    linarith
  -- Good 4-tuple predicate for (p, (q1, q2, q3))
  let good (p : ℝ²) (t : ℝ² × ℝ² × ℝ²) : Prop :=
    ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²) ∧
    p ∉ line[ℝ, t.1, t.2.1] ∧ p ∉ line[ℝ, t.2.1, t.2.2] ∧ p ∉ line[ℝ, t.2.2, t.1] ∧
    line[ℝ, t.1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, t.2.1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, t.2.2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  let Triples : Finset (ℝ² × ℝ² × ℝ²) := S ×ˢ (S ×ˢ S)
  have hper_p : ∀ p ∈ T, (τ * (S.card : ℝ)) ^ 3 ≤ ((Triples.filter (good p)).card : ℝ) := by
    intro p hpT
    have hNp_lb : 3 * τ * (S.card : ℝ) ≤ ((Np p).card : ℝ) := hNp_card p hpT
    have h2 : ∀ q1 ∈ Np p, τ * (S.card : ℝ) ≤
        (((Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1])).card : ℝ) := by
      intro q1 _
      have hbad : ((Np p).filter (fun q2 => q2 ∈ line[ℝ, p, q1])).card ≤ 4 := by
        refine (Finset.card_le_card ?_).trans (at_most_four hcap p q1)
        intro q hq
        obtain ⟨hqN, hqL⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqN).1, hqL⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := Np p) (fun q2 => q2 ∈ line[ℝ, p, q1])
      have hbadR : (((Np p).filter (fun q2 => q2 ∈ line[ℝ, p, q1])).card : ℝ) ≤ 4 := by exact_mod_cast hbad
      have hsplitR : (((Np p).filter (fun q2 => q2 ∈ line[ℝ, p, q1])).card : ℝ) +
          (((Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1])).card : ℝ) = ((Np p).card : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have h3 : ∀ q1 ∈ Np p, ∀ q2 ∈ Np p, τ * (S.card : ℝ) ≤
        (((Np p).filter (fun q3 =>
          q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card : ℝ) := by
      intro q1 _ q2 _
      let Bad := S.filter (fun q => q ∈ line[ℝ, p, q1]) ∪
        S.filter (fun q => q ∈ line[ℝ, p, q2]) ∪
        S.filter (fun q => q ∈ line[ℝ, q1, q2])
      have hBad_card : Bad.card ≤ 12 := by
        have h1 := at_most_four hcap p q1
        have h2' := at_most_four hcap p q2
        have h3' := at_most_four hcap q1 q2
        have hu1 := Finset.card_union_le (S.filter (fun q => q ∈ line[ℝ, p, q1]) ∪
          S.filter (fun q => q ∈ line[ℝ, p, q2])) (S.filter (fun q => q ∈ line[ℝ, q1, q2]))
        have hu2 := Finset.card_union_le (S.filter (fun q => q ∈ line[ℝ, p, q1]))
          (S.filter (fun q => q ∈ line[ℝ, p, q2]))
        dsimp only [Bad]
        omega
      have hsub_good : Np p \ Bad ⊆ (Np p).filter (fun q3 =>
          q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2]) := by
        intro q3 hq3
        obtain ⟨hq3N, hq3nB⟩ := Finset.mem_sdiff.mp hq3
        have hq3S : q3 ∈ S := (Finset.mem_filter.mp hq3N).1
        refine Finset.mem_filter.mpr ⟨hq3N, ?_, ?_, ?_⟩
        · intro h; apply hq3nB; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq3S, h⟩))
        · intro h; apply hq3nB; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq3S, h⟩))
        · intro h; apply hq3nB; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq3S, h⟩)
      have hle_nat : (Np p).card ≤ ((Np p).filter (fun q3 =>
          q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card + Bad.card := by
        have h1 := Finset.card_le_card (show Np p ⊆ (Np p \ Bad) ∪ Bad by
          intro q hq; by_cases hB : q ∈ Bad
          · exact Finset.mem_union_right _ hB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hB⟩))
        have h2' := Finset.card_union_le (Np p \ Bad) Bad
        have h3' := Finset.card_le_card hsub_good
        omega
      have hle_real : ((Np p).card : ℝ) ≤ (((Np p).filter (fun q3 =>
          q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card : ℝ) + (Bad.card : ℝ) := by
        exact_mod_cast hle_nat
      have hBadR : (Bad.card : ℝ) ≤ 12 := by exact_mod_cast hBad_card
      linarith
    let Gset : Finset (ℝ² × ℝ² × ℝ²) :=
      (Np p).biUnion fun q1 =>
        ((Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1])).biUnion fun q2 =>
          ((Np p).filter (fun q3 =>
            q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).image fun q3 =>
            (q1, q2, q3)
    have hGsub : Gset ⊆ Triples.filter (good p) := by
      intro t ht
      obtain ⟨q1, hq1, ht1⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨q2, hq2, ht2⟩ := Finset.mem_biUnion.mp ht1
      obtain ⟨q3, hq3, rfl⟩ := Finset.mem_image.mp ht2
      obtain ⟨hq1S, hq1p, hL1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2N, hq2n1⟩ := Finset.mem_filter.mp hq2
      obtain ⟨hq2S, hq2p, hL2⟩ := Finset.mem_filter.mp hq2N
      obtain ⟨hq3N, hq3n1, hq3n2, hq3n12⟩ := Finset.mem_filter.mp hq3
      obtain ⟨hq3S, _, hL3⟩ := Finset.mem_filter.mp hq3N
      have hq12 : q1 ≠ q2 := by
        intro h; apply hq2n1; rw [← h]; exact right_mem_affineSpan_pair ℝ p q1
      have hp12 : p ∉ line[ℝ, q1, q2] := not_mem_line_swap hq1p.symm hq2n1
      have hp23 : p ∉ line[ℝ, q2, q3] := not_mem_line_swap hq2p.symm hq3n2
      have hp31 : p ∉ line[ℝ, q3, q1] := by
        have h13 : p ∉ line[ℝ, q1, q3] := not_mem_line_swap hq1p.symm hq3n1
        change p ∉ affineSpan ℝ {q3, q1}
        rw [Set.pair_comm]
        exact h13
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1S, Finset.mem_product.mpr ⟨hq2S, hq3S⟩⟩,
        not_collinear_of_not_mem_line hq12 hq3n12, hp12, hp23, hp31, hL1, hL2, hL3⟩
    have hGcard : (Gset.card : ℝ) =
        ∑ q1 ∈ Np p, ∑ q2 ∈ (Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1]),
          (((Np p).filter (fun q3 =>
            q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card : ℝ) := by
      have hnat : Gset.card =
          ∑ q1 ∈ Np p, ∑ q2 ∈ (Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1]),
            ((Np p).filter (fun q3 =>
              q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun q2 _ => ?_
            exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
          · intro q2 _ q2' _ hne
            refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1
            obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2
            exact hne (by simpa using congrArg (fun x : ℝ² × ℝ² × ℝ² => x.2.1) h2.symm)
        · intro q1 _ q1' _ hne
          refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
          obtain ⟨_, _, ht1'⟩ := Finset.mem_biUnion.mp ht1
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1'
          obtain ⟨_, _, ht2'⟩ := Finset.mem_biUnion.mp ht2
          obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2'
          exact hne (by simpa using congrArg Prod.fst h2.symm)
      exact_mod_cast hnat
    have hG_lb : (τ * (S.card : ℝ)) ^ 3 ≤ (Gset.card : ℝ) := by
      rw [hGcard]
      have hstep1 : ∀ q1 ∈ Np p,
          (τ * (S.card : ℝ)) ^ 2 ≤
            ∑ q2 ∈ (Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1]),
              (((Np p).filter (fun q3 =>
                q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card : ℝ) := by
        intro q1 hq1
        calc (τ * (S.card : ℝ)) ^ 2
            = (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) := by ring
          _ ≤ (((Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1])).card : ℝ) * (τ * (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (h2 q1 hq1) (by positivity)
          _ = ∑ _q2 ∈ (Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1]), (τ * (S.card : ℝ)) := by simp
          _ ≤ ∑ q2 ∈ (Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1]),
                (((Np p).filter (fun q3 =>
                  q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card : ℝ) :=
              Finset.sum_le_sum fun q2 hq2 => h3 q1 hq1 q2 (Finset.mem_filter.mp hq2).1
      calc (τ * (S.card : ℝ)) ^ 3
          = (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) ^ 2 := by ring
        _ ≤ ((Np p).card : ℝ) * (τ * (S.card : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ∑ _q1 ∈ Np p, (τ * (S.card : ℝ)) ^ 2 := by simp
        _ ≤ ∑ q1 ∈ Np p, ∑ q2 ∈ (Np p).filter (fun q2 => q2 ∉ line[ℝ, p, q1]),
              (((Np p).filter (fun q3 =>
                q3 ∉ line[ℝ, p, q1] ∧ q3 ∉ line[ℝ, p, q2] ∧ q3 ∉ line[ℝ, q1, q2])).card : ℝ) :=
            Finset.sum_le_sum hstep1
    have hle : (Gset.card : ℝ) ≤ ((Triples.filter (good p)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hGsub
    linarith
  -- Double count (p, t) ∈ T × Triples with good p t
  have htot : τ ^ 4 * (S.card : ℝ) ^ 4 ≤ ∑ t ∈ Triples, ((T.filter (fun p => good p t)).card : ℝ) := by
    have hbip_nat : (∑ p ∈ T, (Triples.filter (fun t => good p t)).card) =
        ∑ t ∈ Triples, (T.filter (fun p => good p t)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
    have hbip_real : (∑ p ∈ T, ((Triples.filter (fun t => good p t)).card : ℝ)) =
        ∑ t ∈ Triples, ((T.filter (fun p => good p t)).card : ℝ) := by
      exact_mod_cast hbip_nat
    rw [← hbip_real]
    calc τ ^ 4 * (S.card : ℝ) ^ 4
        = (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) ^ 3 := by ring
      _ ≤ (T.card : ℝ) * (τ * (S.card : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right hTcard (by positivity)
      _ = ∑ _p ∈ T, (τ * (S.card : ℝ)) ^ 3 := by simp
      _ ≤ ∑ p ∈ T, ((Triples.filter (fun t => good p t)).card : ℝ) :=
          Finset.sum_le_sum hper_p
  have hTriples_card : (Triples.card : ℝ) = (S.card : ℝ) ^ 3 := by
    have hnat : Triples.card = S.card * (S.card * S.card) := by
      simp [Triples, Finset.card_product]
    have hR : (Triples.card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) * (S.card : ℝ)) := by exact_mod_cast hnat
    linarith [show (S.card : ℝ) * ((S.card : ℝ) * (S.card : ℝ)) = (S.card : ℝ) ^ 3 by ring]
  have hex : ∃ t ∈ Triples, η * (S.card : ℝ) ≤ ((T.filter (fun p => good p t)).card : ℝ) := by
    by_contra h
    push Not at h
    have hne : Triples.Nonempty := by
      have hpos : 0 < (Triples.card : ℝ) := by rw [hTriples_card]; positivity
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hlt : ∑ t ∈ Triples, ((T.filter (fun p => good p t)).card : ℝ) <
        ∑ _t ∈ Triples, η * (S.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne h
    simp only [Finset.sum_const, nsmul_eq_mul, hTriples_card, η] at hlt
    linarith [show (S.card : ℝ) ^ 3 * (τ ^ 4 * (S.card : ℝ)) = τ ^ 4 * (S.card : ℝ) ^ 4 by ring]
  obtain ⟨⟨q1, q2, q3⟩, hqT, hWcard⟩ := hex
  obtain ⟨hq1S, hq23⟩ := Finset.mem_product.mp hqT
  obtain ⟨hq2S, hq3S⟩ := Finset.mem_product.mp hq23
  let W := T.filter (fun p => good p (q1, q2, q3))
  have hWpos : 0 < (W.card : ℝ) := by
    have : 0 < η * (S.card : ℝ) := by dsimp [η]; positivity
    linarith
  obtain ⟨p0, hp0W⟩ := Finset.card_pos.mp (by exact_mod_cast hWpos : 0 < W.card)
  have hncol : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) := (Finset.mem_filter.mp hp0W).2.1
  refine ⟨q1, q2, q3, hq1S, hq2S, hq3S, hncol, W, Finset.filter_subset _ T, hWcard, ?_⟩
  intro p hpW
  exact (Finset.mem_filter.mp hpW).2.2

end FocalTriangle

namespace StandardFrame

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R1_H1_R4
open scoped Classical

/-- The edge vectors of a noncollinear triangle form a basis. Its inverse coordinate
map sends the triangle to the origin and the two standard unit vectors. -/
private theorem normalize_triangle (a b c : ℝ²)
    (noncol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ², e a = 0 ∧ e b = EuclideanSpace.single 0 1 ∧
      e c = EuclideanSpace.single 1 1 := by
  have hi : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr noncol
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))] at hi
  have hv : LinearIndependent ℝ ![b - a, c - a] := by
    convert! hi using 1
    funext i
    fin_cases i <;> rfl
  let B := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  let U := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let E := B.equiv U (Equiv.refl (Fin 2))
  have edges (i : Fin 2) : B i = ![b - a, c - a] i := by
    change (basisOfLinearIndependentOfCardEqFinrank hv _ : Module.Basis _ _ _) i = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have maps (i : Fin 2) : E (![b - a, c - a] i) = EuclideanSpace.single i 1 := by
    rw [← edges i]
    simp [E, U, EuclideanSpace.basisFun_apply]
  refine ⟨AffineEquiv.ofLinearEquiv E a (0 : ℝ²), by simp, ?_, ?_⟩
  · simpa [AffineEquiv.ofLinearEquiv_apply] using maps 0
  · simpa [AffineEquiv.ofLinearEquiv_apply] using maps 1

private theorem map_line (e : ℝ² ≃ᵃ[ℝ] ℝ²) (a b : ℝ²) :
    (line[ℝ, a, b]).map e.toAffineMap = line[ℝ, e a, e b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

private theorem off_image_line (e : ℝ² ≃ᵃ[ℝ] ℝ²) {a b p : ℝ²} (h : p ∉ line[ℝ, a, b]) :
    e p ∉ line[ℝ, e a, e b] := by
  rw [← map_line]
  exact fun hp => h ((AffineSubspace.mem_map_iff_mem_of_injective (f := e.toAffineMap) e.injective).mp hp)

private theorem pencil_image_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L M he
  have eq := congrArg (fun V : AffineSubspace ℝ ℝ² => V.comap e.toAffineMap) he
  simpa only [AffineSubspace.comap_map_eq_of_injective (f := e.toAffineMap) e.injective] using eq

/-- Transport both the three specified lines and each point's full pencil through the frame. -/
theorem normalize_marked : H1 := by
  classical
  intro τ hτ
  obtain ⟨δ, hδ, N, triangles⟩ := FocalTriangle.h1 τ hτ
  refine ⟨min δ τ, lt_min hδ hτ, N, ?_⟩
  intro S T hN hTS hcap hdense pencils
  obtain ⟨a, b, c, ha, hb, hc, noncol, W, hWT, hW, incident⟩ :=
    triangles S T hN hTS hcap hdense pencils
  obtain ⟨e, ea, eb, ec⟩ := normalize_triangle a b c noncol
  have map_rich {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
      L.map e.toAffineMap ∈ linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²) := by
    simpa only [Finset.coe_image] using affineEquiv_preserves_linesWithPointsFor e h
  have map_join {u v : ℝ²} (h : line[ℝ, u, v] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
      line[ℝ, e u, e v] ∈ linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²) := by
    rw [← map_line]
    exact map_rich h
  refine ⟨e, Finset.mem_image.mpr ⟨a, ha, ea⟩, Finset.mem_image.mpr ⟨b, hb, eb⟩,
    Finset.mem_image.mpr ⟨c, hc, ec⟩, ?_, W.image e, Finset.image_subset_image hWT, ?_, ?_⟩
  · simpa only [Finset.coe_image] using affineEquiv_preserves_nonCollinearFor e hcap
  · rw [Finset.card_image_of_injective _ e.injective]
    exact (mul_le_mul_of_nonneg_right (min_le_left δ τ) (Nat.cast_nonneg S.card)).trans hW
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨offAB, offBC, offCA, Aw, Bw, Cw⟩ := incident w hw
    have offAC : w ∉ line[ℝ, a, c] := by rwa [Set.pair_comm a c]
    have hAB := off_image_line e offAB
    have hAC := off_image_line e offAC
    have hBC := off_image_line e offBC
    rw [ea, eb] at hAB
    rw [ea, ec] at hAC
    rw [eb, ec] at hBC
    obtain ⟨sideAB, sideAC, sideBC⟩ := standard_frame_sides_iff (e w)
    refine ⟨fun hx => hAC (sideAC.mpr hx), fun hy => hAB (sideAB.mpr hy),
      fun hxy => hBC (sideBC.mpr hxy), ?_, ?_, ?_, ?_⟩
    · simpa only [ea] using map_join Aw
    · simpa only [eb] using map_join Bw
    · simpa only [ec] using map_join Cw
    · obtain ⟨A, hA, hlines⟩ := pencils w (hWT hw)
      refine ⟨A.image (fun L => L.map e.toAffineMap), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (pencil_image_injective e)]
        exact (mul_le_mul_of_nonneg_right (min_le_right δ τ) (Nat.cast_nonneg S.card)).trans hA
      · intro L hL
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨hwK, hK4⟩ := hlines K hK
        exact ⟨AffineSubspace.mem_map_of_mem _ hwK, map_rich hK4⟩

end StandardFrame

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4.H1 := StandardFrame.normalize_marked

