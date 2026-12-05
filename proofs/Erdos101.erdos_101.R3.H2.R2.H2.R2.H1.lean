import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R2.H1

Using `N = 16 * C * s ^ 2 + 4 * C + 1`:
1. `B.card ^ 2 ≤ C * T.card` forces `2 * B.card ≤ T.card` and `4 * s * B.card ≤ 3 * T.card`
   (in fact `4 * s * B.card ≤ T.card`), so `T.card ≤ 2 * (T \ B).card`.
2. Each anchor `b ∈ B` lies on at most `(T.card - 1) / 3` four-point lines of `T`, so at
   most `B.card * T.card / 3` four-point lines meet `B`. Deleting them preserves at least
   `3 / 4` of the target density completely inside `U = T \ B`.
3. `NonCollinearFor 5 T` caps every anchor join `line[ℝ, a, b]` (`a ≠ b ∈ B`) at 2 points
   of `U = T \ B`, and disjointness of `U` and `B` ensures any two distinct anchor joins
   meeting at `p ∈ U` have four pairwise distinct anchor endpoints.

Credit: @DPS0340
-/

namespace Proof40278H2R2H1

open EuclideanGeometry
open scoped Classical

private lemma line_through_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {a b : ℝ²}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

private lemma pencil_three_le {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p : ℝ²} (hp : p ∈ T) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ T.card - 1 := by
  let P := A.filter (fun L => p ∈ L)
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (T.filter (fun q => q ∈ L)).erase p
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    refine Finset.disjoint_left.mpr fun q hqL hqM => ?_
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through_four (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through_four (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard : ∀ L ∈ P, (others L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    dsimp [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩),
      OMA.R_Erdos101_erdos_101_R3_H2_R2.four_card (hA L hLA)]
  have hsub : P.biUnion others ⊆ T.erase p := by
    intro q hq
    obtain ⟨L, _, hq'⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq'
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc 3 * P.card = ∑ _L ∈ P, 3 := by simp [mul_comm]
    _ = ∑ L ∈ P, (others L).card := Finset.sum_congr rfl fun L hL => (hcard L hL).symm
    _ = (P.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (T.erase p).card := Finset.card_le_card hsub
    _ = T.card - 1 := Finset.card_erase_of_mem hp

private lemma mem_four_of_sdiff {T B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (hno : ∀ b ∈ B, b ∉ L) :
    L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) := by
  have heq : (L : Set ℝ²) ∩ ((T \ B : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxL, hxT, _⟩; exact ⟨hxL, hxT⟩
    · rintro ⟨hxL, hxT⟩; exact ⟨hxL, hxT, fun hxB => hno x hxB hxL⟩
  have hncard : ((L : Set ℝ²) ∩ ((T \ B : Finset ℝ²) : Set ℝ²)).ncard = 4 := by
    rw [heq]; exact hL.2
  have hcard : ((T \ B).filter (fun q => q ∈ L)).card = 4 := by
    have hset : (((T \ B).filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) =
        (L : Set ℝ²) ∩ ((T \ B : Finset ℝ²) : Set ℝ²) := by
      ext q; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]; exact hncard
  have h1lt : 1 < ((T \ B).filter (fun q => q ∈ L)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  obtain ⟨haU, haL⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbU, hbL⟩ := Finset.mem_filter.mp hb
  exact ⟨⟨a, haU, b, hbU, hab, line_through_four hL haL hbL hab⟩, hncard⟩

private lemma anchor_line_cap_two {T B : Finset ℝ²} (hBT : B ⊆ T)
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let F := (T \ B).filter (fun p => p ∈ line[ℝ, a, b])
  let S5 : Finset ℝ² := insert a (insert b F)
  have ha_not : a ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ha
  have hb_not : b ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hb
  have ha_not2 : a ∉ insert b F := by simp only [Finset.mem_insert, not_or]; exact ⟨hab, ha_not⟩
  have hcard : 5 ≤ S5.card := by
    have hFgt : 2 < F.card := hgt
    rw [Finset.card_insert_of_notMem ha_not2, Finset.card_insert_of_notMem hb_not]; omega
  obtain ⟨W, hWS5, hW5⟩ := Finset.exists_subset_card_eq hcard
  have hWT : (W : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hxS := hWS5 hx
    simp only [S5, F, Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff] at hxS
    rcases hxS with hxa | hxb | ⟨⟨hxT, _⟩, _⟩
    · rw [hxa]; exact hBT ha
    · rw [hxb]; exact hBT hb
    · exact hxT
  have hWL : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := by
    intro x hx
    have hxS := hWS5 hx
    simp only [S5, F, Finset.mem_insert, Finset.mem_filter] at hxS
    rcases hxS with hxa | hxb | ⟨_, hxL⟩
    · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
    · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
    · exact hxL
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hcap (W : Set ℝ²) hWT W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) (hLcol.subset hWL)

theorem h1 : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H1 := by
  intro s C hs
  refine ⟨16 * C * s ^ 2 + 4 * C + 1, ?_⟩
  intro T B hNT hcap hBT hBcard hgen hdense
  dsimp only
  let U := T \ B
  have hB2 : 2 * B.card ≤ T.card := by
    by_contra hlt
    push Not at hlt
    have h1 : T.card ^ 2 < 4 * B.card ^ 2 := by nlinarith
    have h2 : 4 * B.card ^ 2 ≤ 4 * C * T.card := by nlinarith
    have h3 : 4 * C * T.card < T.card ^ 2 := by nlinarith
    omega
  have hUsize : T.card ≤ 2 * U.card := by
    have hcard : U.card = T.card - B.card := Finset.card_sdiff_of_subset hBT
    omega
  have h4sB : 4 * s * B.card ≤ T.card := by
    by_contra hlt
    push Not at hlt
    have h1 : T.card ^ 2 < 16 * s ^ 2 * B.card ^ 2 := by nlinarith
    have h2 : 16 * s ^ 2 * B.card ^ 2 ≤ 16 * C * s ^ 2 * T.card := by nlinarith
    have h3 : 16 * C * s ^ 2 * T.card < T.card ^ 2 := by nlinarith
    omega
  have hUdense : 3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
    let AT := (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T).toFinset
    let AU := (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite U).toFinset
    have hAT_card : AT.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard :=
      (Set.ncard_eq_toFinset_card _ (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T)).symm
    have hAU_card : AU.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
      (Set.ncard_eq_toFinset_card _ (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite U)).symm
    have hAT_mem : ∀ L ∈ AT, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL =>
      (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T).mem_toFinset.mp hL
    let Ameet := AT.filter (fun L => ∃ b ∈ B, b ∈ L)
    let Afree := AT.filter (fun L => ¬ ∃ b ∈ B, b ∈ L)
    have hsplit : Ameet.card + Afree.card = AT.card :=
      Finset.card_filter_add_card_filter_not (s := AT) (fun L => ∃ b ∈ B, b ∈ L)
    have hfree_sub : Afree ⊆ AU := by
      intro L hL
      obtain ⟨hLAT, hno⟩ := Finset.mem_filter.mp hL
      push Not at hno
      exact (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite U).mem_toFinset.mpr
        (mem_four_of_sdiff (hAT_mem L hLAT) hno)
    have hmeet_bound : 3 * Ameet.card ≤ B.card * T.card := by
      have hcov : Ameet ⊆ B.biUnion (fun b => AT.filter (fun L => b ∈ L)) := by
        intro L hL
        obtain ⟨hLAT, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hLAT, hbL⟩⟩
      have hle : Ameet.card ≤ ∑ b ∈ B, (AT.filter (fun L => b ∈ L)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      calc 3 * Ameet.card ≤ 3 * ∑ b ∈ B, (AT.filter (fun L => b ∈ L)).card := Nat.mul_le_mul_left 3 hle
        _ = ∑ b ∈ B, 3 * (AT.filter (fun L => b ∈ L)).card := Finset.mul_sum ..
        _ ≤ ∑ _b ∈ B, T.card := Finset.sum_le_sum fun b hb =>
            (pencil_three_le hAT_mem (hBT hb)).trans (Nat.sub_le _ _)
        _ = B.card * T.card := by simp
    have hfree_le : Afree.card ≤ AU.card := Finset.card_le_card hfree_sub
    have hBT_le : 4 * s * B.card * T.card ≤ T.card ^ 2 := by
      have := Nat.mul_le_mul_right T.card h4sB; nlinarith
    rw [← hAU_card]
    rw [← hAT_card] at hdense
    nlinarith
  refine ⟨hUsize, hUdense, fun a ha b hb hab => anchor_line_cap_two hBT hcap ha hb hab, ?_⟩
  intro p hpU
  obtain ⟨hpT, hpnotB⟩ := Finset.mem_sdiff.mp hpU
  rcases hgen p hpT with hpB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hline, hp1, hp2⟩
  · exact absurd hpB hpnotB
  · have hneq : ∀ x ∈ B, x ∈ line[ℝ, a, b] → x ∈ line[ℝ, c, d] → False := by
      intro x hxB hx1 hx2
      have hpx : p ≠ x := fun h => hpnotB (h ▸ hxB)
      exact hline ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hx1 hpx).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hx2 hpx))
    refine ⟨a, ha, b, hb, c, hc, d, hd, hab, ?_, ?_, ?_, ?_, hcd, hline, hp1, hp2⟩
    · intro h; exact hneq a ha (left_mem_affineSpan_pair ℝ a b) (h ▸ left_mem_affineSpan_pair ℝ c d)
    · intro h; exact hneq a ha (left_mem_affineSpan_pair ℝ a b) (h ▸ right_mem_affineSpan_pair ℝ c d)
    · intro h; exact hneq b hb (right_mem_affineSpan_pair ℝ a b) (h ▸ left_mem_affineSpan_pair ℝ c d)
    · intro h; exact hneq b hb (right_mem_affineSpan_pair ℝ a b) (h ▸ right_mem_affineSpan_pair ℝ c d)

end Proof40278H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H1 :=
  Proof40278H2R2H1.h1
