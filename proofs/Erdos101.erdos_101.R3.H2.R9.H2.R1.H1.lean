import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R9.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R9.H2.R1
-- Credit: @futurum-dev
-- four_lines_finite, four_points, line_through and line_mem_four_of_subset are copied from the merged reduction
-- Erdos101.erdos_101.R5.

/-! Let N = 16 s^2 C + 4 s (2 D + 4 D^2). Among the four-point lines of T discard those through a point of B (at
most |B| |T| <= |T|^2 / (4 s), since |B|^2 <= C |T| forces 4 s |B| <= |T|) and those spanned by two points of T \ B
at anchor-secant distance at most 2 (at most (2 D + 4 D^2) |T| <= |T|^2 / (4 s) by the bound of the reduction).
At least |T|^2 / (2 s) lines G remain. Choose A' inside G maximizing 4 s |A'| - |T| |V(A')|, V(A') the points of T
on lines of A': then 4 s |A'| >= 4 s |G| - |T|^2 >= |T|^2 and every point of U' = V(A') has degree at least
|T| / (4 s) (removing its lines cannot increase the functional). Every line of A' keeps its four points in U'. -/

namespace OMA101Core

open EuclideanGeometry
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_mem_four_of_subset {V S : Finset ℝ²} (hVS : V ⊆ S)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ V) :
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  have hcardS : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL
  have hflt : V.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpV, hpL⟩
      exact ⟨hVS hpV, hpL⟩
    · rintro ⟨hpS, hpL⟩
      exact ⟨hsub (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpL⟩
  have hgt : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hgt
  have hpV : p ∈ V := hsub hp
  have hqV : q ∈ V := hsub hq
  have hpL : p ∈ L := (Finset.mem_filter.mp hp).2
  have hqL : q ∈ L := (Finset.mem_filter.mp hq).2
  refine ⟨⟨p, hpV, q, hqV, hne, line_through hL hpL hqL hne⟩, ?_⟩
  have he : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext r
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset, hflt, hcardS]

lemma core (T : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (m : ℕ) :
    ∃ A' ⊆ G, m * G.card ≤ m * A'.card + T.card * T.card ∧
      ∀ p ∈ T, (∃ L ∈ A', p ∈ L) → T.card ≤ m * (A'.filter (fun L => p ∈ L)).card := by
  let V : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun L' => T.filter (fun p => ∃ L ∈ L', p ∈ L)
  let f : Finset (AffineSubspace ℝ ℝ²) → ℤ :=
    fun L' => (m : ℤ) * (L'.card : ℤ) - (T.card : ℤ) * ((V L').card : ℤ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image G.powerset f
    ⟨G, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (m : ℤ) * (G.card : ℤ) - (T.card : ℤ) * ((V G).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax G (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hV' : ((V G).card : ℤ) ≤ (T.card : ℤ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have a : (T.card : ℤ) * ((V G).card : ℤ) ≤ (T.card : ℤ) * (T.card : ℤ) :=
      mul_le_mul_of_nonneg_left hV' (Nat.cast_nonneg _)
    have b : (0 : ℤ) ≤ (T.card : ℤ) * ((V Ls).card : ℤ) := by positivity
    have hgoal : (m : ℤ) * (G.card : ℤ) ≤ (m : ℤ) * (Ls.card : ℤ) + (T.card : ℤ) * (T.card : ℤ) := by
      linarith
    exact_mod_cast hgoal
  · intro p hpT hex
    have hpV : p ∈ V Ls := Finset.mem_filter.mpr ⟨hpT, hex⟩
    have h2 : (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ)
        - (T.card : ℤ) * ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun L => ¬ p ∈ L)) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, L, hL, hqL⟩ := Finset.mem_filter.mp hq
      obtain ⟨hLs', hpL⟩ := Finset.mem_filter.mp hL
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqT, L, hLs', hqL⟩⟩
      rintro rfl
      exact hpL hqL
    have hVc : (V (Ls.filter (fun L => ¬ p ∈ L))).card + 1 ≤ (V Ls).card := by
      have h3 := Finset.card_le_card hVsub
      rw [Finset.card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := Finset.card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun L => p ∈ L)).card + (Ls.filter (fun L => ¬ p ∈ L)).card
        = Ls.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext L
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hVc' : ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1 ≤ ((V Ls).card : ℤ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) = (Ls.card : ℤ) := by
      exact_mod_cast hsplit
    have hT : (T.card : ℤ) * (((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1)
        ≤ (T.card : ℤ) * ((V Ls).card : ℤ) :=
      mul_le_mul_of_nonneg_left hVc' (Nat.cast_nonneg _)
    have e : (m : ℤ) * (Ls.card : ℤ) = (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) := by
      rw [← hsplit']
      ring
    have hfin : (T.card : ℤ) ≤ (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ) := by
      linarith
    exact_mod_cast hfin

end OMA101Core

open EuclideanGeometry OMA101Core in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1.H1 := by
  intro s C D hs
  refine ⟨16 * s ^ 2 * C + 4 * s * (2 * D + 4 * D ^ 2), ?_⟩
  intro T B K hN hnc hBT hBC hdeg hdense
  have hfin := four_lines_finite T
  have hL4mem : ∀ L, L ∈ hfin.toFinset ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L => hfin.mem_toFinset
  have hdense' : T.card ^ 2 ≤ s * hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hdense
  let U := T \ B
  let N1 : ℝ² → Finset ℝ² :=
    fun p => (K.filter (fun M => p ∈ M)).biUnion (fun M => U.filter (fun q => q ∈ M))
  let N2 : ℝ² → Finset ℝ² := fun p => N1 p ∪ (N1 p).biUnion N1
  let Bad := U.biUnion (fun p => (N2 p).image (fun q => line[ℝ, p, q]))
  have hBad : Bad.card ≤ (2 * D + 4 * D ^ 2) * T.card :=
    OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1.dist2_secant_lines_card_le hnc hBT hdeg
  let LB := hfin.toFinset.filter (fun L => ∃ a ∈ B, a ∈ L)
  have hLB : LB.card ≤ B.card * T.card := by
    have hsub : LB ⊆ (B ×ˢ T).image (fun x => line[ℝ, x.1, x.2]) := by
      intro L hL
      obtain ⟨hL4, a, haB, haL⟩ := Finset.mem_filter.mp hL
      have hL' := (hL4mem L).mp hL4
      have h4 := four_points hL'
      obtain ⟨q, hq, hqa⟩ := Finset.exists_mem_ne
        (by omega : 1 < (T.filter (fun p => p ∈ L)).card) a
      obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_image.mpr ⟨(a, q), Finset.mem_product.mpr ⟨haB, hqT⟩,
        line_through hL' haL hqL (Ne.symm hqa)⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
  let G := hfin.toFinset \ (Bad ∪ LB)
  have hG : hfin.toFinset.card ≤ G.card + (Bad.card + LB.card) := by
    have h1 : hfin.toFinset ⊆ G ∪ (Bad ∪ LB) := by
      intro L hL
      by_cases h : L ∈ Bad ∪ LB
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL, h⟩)
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  obtain ⟨A', hA'G, hA'size, hA'deg⟩ := core T G (4 * s)
  have h2 : 16 * s ^ 2 * C ≤ T.card := le_trans (Nat.le_add_right _ _) hN
  have h3 : 4 * s * (2 * D + 4 * D ^ 2) ≤ T.card := le_trans (Nat.le_add_left _ _) hN
  have hsB : 4 * s * B.card ≤ T.card := by
    by_contra hcon
    have hcon' : T.card < 4 * s * B.card := not_le.mp hcon
    have h1 : T.card * T.card < (4 * s * B.card) * (4 * s * B.card) :=
      Nat.mul_self_lt_mul_self hcon'
    have ha := Nat.mul_le_mul_left (16 * s ^ 2) hBC
    have hb := Nat.mul_le_mul_right T.card h2
    nlinarith
  have hLB' : 4 * s * LB.card ≤ T.card * T.card :=
    calc 4 * s * LB.card ≤ 4 * s * (B.card * T.card) := Nat.mul_le_mul_left _ hLB
      _ = (4 * s * B.card) * T.card := by ring
      _ ≤ T.card * T.card := Nat.mul_le_mul_right _ hsB
  have hBad' : 4 * s * Bad.card ≤ T.card * T.card :=
    calc 4 * s * Bad.card ≤ 4 * s * ((2 * D + 4 * D ^ 2) * T.card) := Nat.mul_le_mul_left _ hBad
      _ = (4 * s * (2 * D + 4 * D ^ 2)) * T.card := by ring
      _ ≤ T.card * T.card := Nat.mul_le_mul_right _ h3
  have hGsize : 2 * (T.card * T.card) ≤ 4 * s * G.card := by
    have h4 : 4 * (T.card * T.card) ≤ 4 * s * hfin.toFinset.card := by nlinarith
    have h5 := Nat.mul_le_mul_left (4 * s) hG
    nlinarith
  have hU'sub : T.filter (fun p => ∃ L ∈ A', p ∈ L) ⊆ T \ B := by
    intro p hp
    obtain ⟨hpT, L, hL, hpL⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨hpT, fun hpB => ?_⟩
    have hLG := Finset.mem_sdiff.mp (hA'G hL)
    exact hLG.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLG.1, p, hpB, hpL⟩))
  refine ⟨T.filter (fun p => ∃ L ∈ A', p ∈ L), hU'sub, A', ?_, ?_, ?_⟩
  · intro L hL
    have hLG := Finset.mem_sdiff.mp (hA'G hL)
    have hL' := (hL4mem L).mp hLG.1
    refine ⟨line_mem_four_of_subset (Finset.filter_subset _ _) hL' (fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, L, hL, (Finset.mem_filter.mp hp).2⟩), ?_⟩
    intro p hp q hq hpq hpL hqL
    have hpU : p ∈ U := hU'sub hp
    have hqU : q ∈ U := hU'sub hq
    have hline : line[ℝ, p, q] = L := line_through hL' hpL hqL hpq
    have key : q ∉ N2 p := fun hq2 => hLG.2 (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p, hpU, Finset.mem_image.mpr ⟨q, hq2, hline⟩⟩))
    refine ⟨fun M hM hpM hqM => key (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨M, Finset.mem_filter.mpr ⟨hM, hpM⟩, Finset.mem_filter.mpr ⟨hqU, hqM⟩⟩)),
      fun r hr M1 hM1 M2 hM2 hpM1 hrM1 hrM2 hqM2 => key (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_biUnion.mpr
          ⟨M1, Finset.mem_filter.mpr ⟨hM1, hpM1⟩, Finset.mem_filter.mpr ⟨hr, hrM1⟩⟩,
          Finset.mem_biUnion.mpr
            ⟨M2, Finset.mem_filter.mpr ⟨hM2, hrM2⟩, Finset.mem_filter.mpr ⟨hqU, hqM2⟩⟩⟩))⟩
  · rw [sq]
    omega
  · intro p hp
    obtain ⟨hpT, hex⟩ := Finset.mem_filter.mp hp
    exact hA'deg p hpT hex
