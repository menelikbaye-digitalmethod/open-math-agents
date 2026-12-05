import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R26 of Erdős Problem 101

/-!
# Two-Center Bipencil Perspective Grid and Quadratic Off-`S` Ghost-Intersection Extraction (`R26`)

We reduce `Erdos101.erdos_101` via the Cartesian perspective grid formed by two heavy four-point
line pencils `Ba` and `Bb` centered at distinct vertices `a ≠ b ∈ S`:

1. **Sharp `1 / 12 ≤ ε` Steiner Cutoff (`n ≥ 0`) & Two Heavy Pencils (`a ≠ b ∈ Hcen`)**:
   disjoint ordered-pair packing settles all `1 / 12 ≤ ε` unconditionally. For `0 < ε < 1 / 12`
   and `ε * |S|² < |B|`, degree double-counting yields `2 * ε * |S| ≤ |Hcen|` vertices of degree
   `≥ 2 * ε * |S|`, providing two distinct centers `a ≠ b ∈ Hcen` with non-collinear pencils
   `Ba = {L ∈ B : a ∈ L ∧ b ∉ L}` and `Bb = {M ∈ B : b ∈ M ∧ a ∉ M}` of size `≥ 2 * ε * |S| - 1`.
2. **Bipencil Perspective Grid & Quadratic Off-`S` Ghost-Point Set (`H1`)**:
   for each `L ∈ Ba`, at most `1` line in `Bb` is parallel to `L` and at most `3` lines in `Bb`
   meet `L` at a point of `S`. `H1` extracts `E ⊆ Ba ×ˢ Bb` (`|Ba| * |Bb| ≤ |E| + 4 * |Ba|`) and
   an injective intersection map `g : E → ℝ² \ S`, producing a set `Ghost ⊆ ℝ²` disjoint from `S`
   of quadratic size `ε ^ 2 * |S|² ≤ |Ghost|` whose points are pairwise distinct off-`S` crossings
   of `Ba` and `Bb`.
-/

namespace OMA.R_Erdos101_erdos_101_R26

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Exact two-center bipencil grid injection: for any distinct `a ≠ b ∈ S` on a four-point line
family `B`, all but at most `4 * |Ba|` pairs `(L, M) ∈ Ba ×ˢ Bb` intersect injectively at pairwise
distinct off-`S` points `g (L, M) ∈ L ∩ M \ S`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (a b : ℝ²),
    a ∈ S → b ∈ S → a ≠ b →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let Ba := B.filter (fun L => a ∈ L ∧ b ∉ L)
    let Bb := B.filter (fun M => b ∈ M ∧ a ∉ M)
    ∃ (E : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²))
      (g : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ²),
      E ⊆ Ba ×ˢ Bb ∧
      Ba.card * Bb.card ≤ E.card + 4 * Ba.card ∧
      (∀ lm ∈ E, g lm ∈ lm.1 ∧ g lm ∈ lm.2 ∧ g lm ∉ S) ∧
      Set.InjOn g (E : Set (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, there are no arbitrarily large five-free
planar point sets carrying `ε * |S|² < |B|`, two distinct heavy centers `a ≠ b ∈ S` with pencils
`Ba, Bb ⊆ B` of size `≥ ε * |S|`, on-`S` crossing bound `≤ 3 * |Ba|`, and a disjoint off-`S`
perspective ghost-grid `Ghost ⊆ ℝ² \ S` of size `≥ ε ^ 2 * |S|²`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Ghost : Finset ℝ²) (B Ba Bb : Finset (AffineSubspace ℝ ℝ²)) (a b : ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      a ∈ S → b ∈ S → a ≠ b →
      Ba = B.filter (fun L => a ∈ L ∧ b ∉ L) →
      Bb = B.filter (fun M => b ∈ M ∧ a ∉ M) →
      ε * (S.card : ℝ) ≤ (Ba.card : ℝ) →
      ε * (S.card : ℝ) ≤ (Bb.card : ℝ) →
      ((Ba ×ˢ Bb).filter (fun lm => ∃ q ∈ S, q ∈ lm.1 ∧ q ∈ lm.2)).card ≤ 3 * Ba.card →
      Disjoint Ghost S →
      ε ^ 2 * (S.card : ℝ) ^ 2 ≤ (Ghost.card : ℝ) →
      (∀ z ∈ Ghost, ∃ L ∈ Ba, ∃ M ∈ Bb, z ∈ L ∧ z ∈ M) →
      False

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma pencil_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a : ℝ²} (haS : a ∈ S) :
    3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1 := by
  let A := B.filter (fun L => a ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase a
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqa, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have e1 := line_through (hB L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hqL1_f).2 hqa.symm
    have e2 := line_through (hB L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hqL2_f).2 hqa.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have ha_mem : a ∈ S.filter (fun q => q ∈ L) :=
      Finset.mem_filter.mpr ⟨haS, (Finset.mem_filter.mp hL).2⟩
    have hc4 := four_points (hB L (Finset.mem_filter.mp hL).1)
    have h1 := Finset.card_erase_add_one ha_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ S.erase a := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqa, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqa, (Finset.mem_filter.mp hqf).1⟩
  calc
    3 * A.card = ∑ L ∈ A, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase a).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem haS

lemma pair_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * B.card ≤ S.card * (S.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one S.card S.card).symm

lemma card_both_mem_le_one {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a b : ℝ²} (hab : a ≠ b) :
    (B.filter (fun L => a ∈ L ∧ b ∈ L)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun L1 h1 L2 h2 => ?_
  obtain ⟨hL1B, ha1, hb1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hL2B, ha2, hb2⟩ := Finset.mem_filter.mp h2
  exact (line_through (hB L1 hL1B) ha1 hb1 hab).symm.trans
    (line_through (hB L2 hL2B) ha2 hb2 hab)

lemma bipencil_onS_crossings_le {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a b : ℝ²} (haS : a ∈ S) :
    let Ba := B.filter (fun L => a ∈ L ∧ b ∉ L)
    let Bb := B.filter (fun M => b ∈ M ∧ a ∉ M)
    ((Ba ×ˢ Bb).filter (fun lm => ∃ q ∈ S, q ∈ lm.1 ∧ q ∈ lm.2)).card ≤ 3 * Ba.card := by
  intro Ba Bb
  let fibL : AffineSubspace ℝ ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    fun L => (Bb.filter (fun M => ∃ q ∈ S, q ∈ L ∧ q ∈ M)).image (fun M => (L, M))
  have hsub_union :
      (Ba ×ˢ Bb).filter (fun lm => ∃ q ∈ S, q ∈ lm.1 ∧ q ∈ lm.2) ⊆ Ba.biUnion fibL := by
    intro lm hlm
    obtain ⟨hlm_prod, hq⟩ := Finset.mem_filter.mp hlm
    obtain ⟨hL, hM⟩ := Finset.mem_product.mp hlm_prod
    exact Finset.mem_biUnion.mpr ⟨lm.1, hL,
      Finset.mem_image.mpr ⟨lm.2, Finset.mem_filter.mpr ⟨hM, hq⟩, Prod.eta lm⟩⟩
  have hfib_le3 : ∀ L ∈ Ba, (fibL L).card ≤ 3 := by
    intro L hL
    obtain ⟨hLB, haL, hbnotL⟩ := Finset.mem_filter.mp hL
    let HitM := Bb.filter (fun M => ∃ q ∈ S, q ∈ L ∧ q ∈ M)
    let remL := (S.filter (fun q => q ∈ L)).erase a
    have hrem_card : remL.card = 3 := by
      have ha_mem : a ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨haS, haL⟩
      have hc4 := four_points (hB L hLB)
      have h1 := Finset.card_erase_add_one ha_mem
      dsimp [remL]; omega
    have hHit_sub : HitM ⊆ remL.biUnion (fun q => Bb.filter (fun M => q ∈ M)) := by
      intro M hM
      obtain ⟨hMBb, q, hqS, hqL, hqM⟩ := Finset.mem_filter.mp hM
      have hqa : q ≠ a := fun heq => (Finset.mem_filter.mp hMBb).2.2 (heq ▸ hqM)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hqa, Finset.mem_filter.mpr ⟨hqS, hqL⟩⟩,
        Finset.mem_filter.mpr ⟨hMBb, hqM⟩⟩
    have hq_le1 : ∀ q ∈ remL, (Bb.filter (fun M => q ∈ M)).card ≤ 1 := by
      intro q hq
      have hqL : q ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
      have hqb : b ≠ q := fun heq => hbnotL (heq ▸ hqL)
      refine Finset.card_le_one.mpr fun M1 h1 M2 h2 => ?_
      obtain ⟨hM1Bb, hq1⟩ := Finset.mem_filter.mp h1
      obtain ⟨hM2Bb, hq2⟩ := Finset.mem_filter.mp h2
      obtain ⟨hM1B, hb1, _⟩ := Finset.mem_filter.mp hM1Bb
      obtain ⟨hM2B, hb2, _⟩ := Finset.mem_filter.mp hM2Bb
      exact (line_through (hB M1 hM1B) hb1 hq1 hqb).symm.trans
        (line_through (hB M2 hM2B) hb2 hq2 hqb)
    have hHit_card : HitM.card ≤ 3 := by
      calc
        HitM.card ≤ (remL.biUnion (fun q => Bb.filter (fun M => q ∈ M))).card :=
          Finset.card_le_card hHit_sub
        _ ≤ ∑ q ∈ remL, (Bb.filter (fun M => q ∈ M)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ remL, 1 := Finset.sum_le_sum hq_le1
        _ = remL.card := by simp
        _ = 3 := hrem_card
    exact Finset.card_image_le.trans hHit_card
  calc
    ((Ba ×ˢ Bb).filter (fun lm => ∃ q ∈ S, q ∈ lm.1 ∧ q ∈ lm.2)).card
      ≤ (Ba.biUnion fibL).card := Finset.card_le_card hsub_union
    _ ≤ ∑ L ∈ Ba, (fibL L).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ Ba, 3 := Finset.sum_le_sum hfib_le3
    _ = Ba.card * 3 := by simp
    _ = 3 * Ba.card := Nat.mul_comm _ _

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε ep
  by_cases hε_ge : (1 / 12 : ℝ) ≤ ε
  · filter_upwards [eventually_ge_atTop 0] with n _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, _cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun _ hL => hfin.mem_toFinset.mp hL
      have hpair := pair_bound hB_mem
      have hle_n2 : 12 * B.card ≤ n ^ 2 := by
        calc
          12 * B.card ≤ S.card * (S.card - 1) := hpair
          _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
          _ = n ^ 2 := by rw [sc, sq]
      have hle_r : 12 * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_n2
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
      have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))
  · push Not at hε_ge
    obtain ⟨N₀, hN₀⟩ := h2 ε ep hε_ge
    let N_min : ℕ := Nat.ceil (5 / ε) + 1
    filter_upwards [eventually_ge_atTop (max N_min N₀)] with n large
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun _ => hfin.mem_toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => (hB_iff L).mp hL
      have hB_4 : ∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4 :=
        fun L hL => four_points (hB_mem L hL)
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      by_contra! hgt
      change ε * (n : ℝ) ^ 2 < (B.card : ℝ) at hgt
      rw [← sc] at hgt
      have hSNmin : N_min ≤ S.card := sc ▸ (le_max_left N_min N₀).trans large
      have hSN₀ : N₀ ≤ S.card := sc ▸ (le_max_right N_min N₀).trans large
      have hεS_ge5 : (5 : ℝ) ≤ ε * (S.card : ℝ) := by
        have hceil : (5 / ε : ℝ) ≤ (Nat.ceil (5 / ε) : ℝ) := Nat.le_ceil _
        have hle_c : (Nat.ceil (5 / ε) : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast (show Nat.ceil (5 / ε) ≤ S.card by dsimp [N_min] at hSNmin; omega)
        have hdiv : (5 / ε : ℝ) ≤ (S.card : ℝ) := hceil.trans hle_c
        linarith [(div_le_iff₀ ep).mp hdiv]
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
        by_contra! hle0
        have : ε * (S.card : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ep.le hle0
        linarith
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      let Hcen := S.filter (fun a => (2 * ε) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ))
      let Lcen := S.filter (fun a => ¬ ((2 * ε) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ)))
      have hHcen_sub : Hcen ⊆ S := Finset.filter_subset _ S
      have hHcen_card : (2 * ε) * (S.card : ℝ) ≤ (Hcen.card : ℝ) := by
        have hbip : (∑ L ∈ B, (S.filter (fun a => a ∈ L)).card) =
            ∑ a ∈ S, (B.filter (fun L => a ∈ L)).card :=
          Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L a => a ∈ L)
        have h4B : 4 * B.card = ∑ a ∈ S, (B.filter (fun L => a ∈ L)).card := by
          rw [← hbip, Finset.sum_congr rfl hB_4, Finset.sum_const, smul_eq_mul, mul_comm]
        let w : ℝ² → ℝ := fun a => ((B.filter (fun L => a ∈ L)).card : ℝ)
        have h4B_r : 4 * (B.card : ℝ) = ∑ a ∈ S, w a := by
          have : ((4 * B.card : ℕ) : ℝ) = ((∑ a ∈ S, (B.filter (fun L => a ∈ L)).card : ℕ) : ℝ) := by
            exact_mod_cast h4B
          simpa [w] using this
        have hsplit : (∑ a ∈ S, w a) = (∑ a ∈ Hcen, w a) + (∑ a ∈ Lcen, w a) :=
          (Finset.sum_filter_add_sum_filter_not S
            (fun a => (2 * ε) * (S.card : ℝ) ≤ w a) w).symm
        have hH_ub : (∑ a ∈ Hcen, w a) ≤ (Hcen.card : ℝ) * (S.card : ℝ) := by
          have hterm : ∀ a ∈ Hcen, w a ≤ (S.card : ℝ) := by
            intro a ha
            have hpenc := pencil_bound hB_mem (hHcen_sub ha)
            have hle : (B.filter (fun L => a ∈ L)).card ≤ S.card := by omega
            dsimp [w]; exact_mod_cast hle
          calc
            ∑ a ∈ Hcen, w a ≤ ∑ _a ∈ Hcen, (S.card : ℝ) := Finset.sum_le_sum hterm
            _ = (Hcen.card : ℝ) * (S.card : ℝ) := by simp
        have hL_ub : (∑ a ∈ Lcen, w a) ≤ (2 * ε) * (S.card : ℝ) ^ 2 := by
          have hterm : ∀ a ∈ Lcen, w a ≤ (2 * ε) * (S.card : ℝ) := fun a ha =>
            le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2)
          have hLc : (Lcen.card : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
          calc
            ∑ a ∈ Lcen, w a ≤ ∑ _a ∈ Lcen, ((2 * ε) * (S.card : ℝ)) := Finset.sum_le_sum hterm
            _ = (Lcen.card : ℝ) * ((2 * ε) * (S.card : ℝ)) := by simp
            _ ≤ (S.card : ℝ) * ((2 * ε) * (S.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hLc (by positivity)
            _ = (2 * ε) * (S.card : ℝ) ^ 2 := by ring
        have hmul : ((2 * ε) * (S.card : ℝ)) * (S.card : ℝ) ≤
            (Hcen.card : ℝ) * (S.card : ℝ) := by nlinarith
        exact le_of_mul_le_mul_right hmul hS_pos
      have hHcen_gt1 : 1 < Hcen.card := by
        have h10 : (10 : ℝ) ≤ (Hcen.card : ℝ) := by linarith
        exact_mod_cast (show (1 : ℝ) < (Hcen.card : ℝ) by linarith)
      obtain ⟨a, haH, b, hbH, hab⟩ := Finset.one_lt_card.mp hHcen_gt1
      obtain ⟨haS, ha_deg⟩ := Finset.mem_filter.mp haH
      obtain ⟨hbS, hb_deg⟩ := Finset.mem_filter.mp hbH
      let Ba := B.filter (fun L => a ∈ L ∧ b ∉ L)
      let Bb := B.filter (fun M => b ∈ M ∧ a ∉ M)
      have hBa_ge : ε * (S.card : ℝ) + 4 ≤ (Ba.card : ℝ) := by
        have hpart : (B.filter (fun L => a ∈ L)).card =
            Ba.card + (B.filter (fun L => a ∈ L ∧ b ∈ L)).card := by
          have := Finset.sum_filter_add_sum_filter_not (B.filter (fun L => a ∈ L))
            (fun L => b ∉ L) (fun _ => (1 : ℕ))
          have heq1 : (B.filter (fun L => a ∈ L)).filter (fun L => b ∉ L) = Ba := by
            ext L; simp [Ba, and_assoc]
          have heq2 : (B.filter (fun L => a ∈ L)).filter (fun L => ¬ b ∉ L) =
              B.filter (fun L => a ∈ L ∧ b ∈ L) := by
            ext L; simp [and_assoc]
          rw [heq1, heq2] at this
          simpa using this.symm
        have hboth := card_both_mem_le_one hB_mem hab
        have hnat : (B.filter (fun L => a ∈ L)).card ≤ Ba.card + 1 := by omega
        have hreal : ((B.filter (fun L => a ∈ L)).card : ℝ) ≤ (Ba.card : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      have hBb_ge : ε * (S.card : ℝ) + 4 ≤ (Bb.card : ℝ) := by
        have hpart : (B.filter (fun M => b ∈ M)).card =
            Bb.card + (B.filter (fun M => b ∈ M ∧ a ∈ M)).card := by
          have := Finset.sum_filter_add_sum_filter_not (B.filter (fun M => b ∈ M))
            (fun M => a ∉ M) (fun _ => (1 : ℕ))
          have heq1 : (B.filter (fun M => b ∈ M)).filter (fun M => a ∉ M) = Bb := by
            ext M; simp [Bb, and_assoc]
          have heq2 : (B.filter (fun M => b ∈ M)).filter (fun M => ¬ a ∉ M) =
              B.filter (fun M => b ∈ M ∧ a ∈ M) := by
            ext M; simp [and_assoc]
          rw [heq1, heq2] at this
          simpa using this.symm
        have hboth := card_both_mem_le_one hB_mem hab.symm
        have hnat : (B.filter (fun M => b ∈ M)).card ≤ Bb.card + 1 := by omega
        have hreal : ((B.filter (fun M => b ∈ M)).card : ℝ) ≤ (Bb.card : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      obtain ⟨E, g, hE_sub, hE_card_nat, hE_props, hE_inj⟩ := h1 S B a b haS hbS hab hB_mem
      let Ghost := E.image g
      have hGhost_disj : Disjoint Ghost S := by
        rw [Finset.disjoint_left]
        intro z hzG hzS
        obtain ⟨lm, hlmE, rfl⟩ := Finset.mem_image.mp hzG
        exact (hE_props lm hlmE).2.2 hzS
      have hGhost_card : ε ^ 2 * (S.card : ℝ) ^ 2 ≤ (Ghost.card : ℝ) := by
        have hG_eq : Ghost.card = E.card := Finset.card_image_of_injOn hE_inj
        have hnat_r : (Ba.card : ℝ) * (Bb.card : ℝ) ≤ (E.card : ℝ) + 4 * (Ba.card : ℝ) := by
          exact_mod_cast hE_card_nat
        have hBa_ge' : ε * (S.card : ℝ) ≤ (Ba.card : ℝ) := by linarith
        have hmul1 : (Ba.card : ℝ) * (ε * (S.card : ℝ) + 4) ≤ (Ba.card : ℝ) * (Bb.card : ℝ) :=
          mul_le_mul_of_nonneg_left hBb_ge (Nat.cast_nonneg _)
        have hE_ge : (Ba.card : ℝ) * (ε * (S.card : ℝ)) ≤ (E.card : ℝ) := by nlinarith
        have hmul2 : (ε * (S.card : ℝ)) * (ε * (S.card : ℝ)) ≤ (Ba.card : ℝ) * (ε * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hBa_ge' (by positivity)
        rw [hG_eq]
        nlinarith
      have hGhost_wit : ∀ z ∈ Ghost, ∃ L ∈ Ba, ∃ M ∈ Bb, z ∈ L ∧ z ∈ M := by
        intro z hzG
        obtain ⟨lm, hlmE, rfl⟩ := Finset.mem_image.mp hzG
        obtain ⟨hLBa, hMBb⟩ := Finset.mem_product.mp (hE_sub hlmE)
        exact ⟨lm.1, hLBa, lm.2, hMBb, (hE_props lm hlmE).1, (hE_props lm hlmE).2.1⟩
      have hcross_le := bipencil_onS_crossings_le (b := b) hB_mem haS
      exact hN₀ S Ghost B Ba Bb a b hSN₀ hnc hB_iff hpair hgt haS hbS hab rfl rfl
        (by linarith) (by linarith) hcross_le hGhost_disj hGhost_card hGhost_wit
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R26
