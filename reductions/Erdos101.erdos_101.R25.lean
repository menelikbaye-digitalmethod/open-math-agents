import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R25 of Erdős Problem 101

/-!
# Asymmetric `(1, 3)` Pointed Partial-Steiner-Triple Regularization and Disjoint Triple Fans (`R25`)

We reduce `Erdos101.erdos_101` via asymmetric `(1, 3)` pointed-collinear triple regularization
rather than `(1, 1, 1, 1)` 4-partite rainbow splitting or `(2, 2)` balanced chord matching.

We prove unconditionally inside `R25`:
1. **Sharp `1 / 12 ≤ ε` Steiner Cutoff (`n ≥ 0`)**:
   disjoint ordered-pair packing across four-point lines proves `12 * |B| ≤ |S|(|S| - 1) ≤ n²`,
   settling all `1 / 12 ≤ ε` unconditionally for every `n`.
2. **Pointed `(1, 3)` Core (`H1`) & Linear 3-Uniform Partial Steiner Triple System on `SB`**:
   `H1` extracts disjoint `SA, SB ⊆ S` (`SA` = unique line heads, `SB` = collinear 3-tuples) and
   `B' ⊆ B` at density `ε / 8` with minimum degree `≥ (ε / 8) * |S|` on `SA ∪ SB`.
   Unconditionally, `B'` injects into a linear 3-uniform hypergraph on `SB` (`6 * |B'| ≤ |SB|(|SB| - 1)`)
   and into `SA × SB` (`3 * |B'| ≤ |SA| * |SB|`).
3. **Pairwise `SB`-Disjoint Concurrent Triple Fans & Linear Part Floors**:
   for every head `a ∈ SA`, all lines `L ∈ B'` passing through `a` cut pairwise disjoint collinear
   triples in `SB`, yielding `3 * deg_{B'}(a) ≤ |SB|` and `(3 * ε / 8) * |S| ≤ |SB|`, while for
   every body point `b ∈ SB`, head-ray injectivity gives `deg_{B'}(b) ≤ |SA|` and `(ε / 8) * |S| ≤ |SA|`.
-/

namespace OMA.R_Erdos101_erdos_101_R25

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Quantitative `(1, 3)` asymmetric pointed-triple bipartition and minimum-degree pruning (`η / 8`)
on any dense four-uniform line hypergraph `(S, B)`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
    0 < η →
    (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
    η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
    ∃ (SA SB : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SA ⊆ S ∧ SB ⊆ S ∧ Disjoint SA SB ∧ B' ⊆ B ∧
      (η / 8) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (SA.filter (fun p => p ∈ L)).card = 1 ∧
        (SB.filter (fun p => p ∈ L)).card = 3) ∧
      (∀ p ∈ SA ∪ SB,
        (η / 8) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, there are no arbitrarily large five-free
planar point sets carrying `ε * |S|² < |B|` and an asymmetric `(1, 3)` pointed-triple sub-hypergraph
`(SA, SB, B')` at density `ε / 8` with linear 3-uniform packing `6 * |B'| ≤ |SB|(|SB| - 1)`,
pairwise `SB`-disjoint concurrent triple fans at every `a ∈ SA`, and linear floors `(ε / 8)|S| ≤ |SA|`,
`(3 * ε / 8)|S| ≤ |SB|`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S SA SB : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      SA ⊆ S → SB ⊆ S → Disjoint SA SB → B' ⊆ B →
      (ε / 8) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      (ε / 8) * (S.card : ℝ) ≤ (SA.card : ℝ) →
      (3 * ε / 8) * (S.card : ℝ) ≤ (SB.card : ℝ) →
      6 * B'.card ≤ SB.card * (SB.card - 1) →
      3 * B'.card ≤ SA.card * SB.card →
      (∀ L ∈ B',
        (SA.filter (fun p => p ∈ L)).card = 1 ∧
        (SB.filter (fun p => p ∈ L)).card = 3) →
      (∀ p ∈ SA ∪ SB,
        (ε / 8) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ a ∈ SA,
        3 * (B'.filter (fun L => a ∈ L)).card ≤ SB.card ∧
        ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → a ∈ L₁ → a ∈ L₂ →
          Disjoint (SB.filter (fun p => p ∈ L₁)) (SB.filter (fun p => p ∈ L₂))) →
      (∀ b ∈ SB, (B'.filter (fun L => b ∈ L)).card ≤ SA.card) →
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

lemma body_triple_packing {S SB : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hSB3 : ∀ L ∈ B', (SB.filter (fun p => p ∈ L)).card = 3) :
    6 * B'.card ≤ SB.card * (SB.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (SB.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard6 : ∀ L ∈ B', (pairsOf L).card = 6 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, hSB3 L hL]
  have hsub : B'.biUnion pairsOf ⊆ SB.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    6 * B'.card = ∑ L ∈ B', (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard6, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ SB.offDiag.card := Finset.card_le_card hsub
    _ = SB.card * SB.card - SB.card := SB.offDiag_card
    _ = SB.card * (SB.card - 1) := (Nat.mul_sub_one SB.card SB.card).symm

lemma head_body_pair_packing {S SA SB : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hAB : Disjoint SA SB)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h13 : ∀ L ∈ B',
      (SA.filter (fun p => p ∈ L)).card = 1 ∧
      (SB.filter (fun p => p ∈ L)).card = 3) :
    3 * B'.card ≤ SA.card * SB.card := by
  let crossOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (SA.filter (fun p => p ∈ L)) ×ˢ (SB.filter (fun q => q ∈ L))
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint crossOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ B', (crossOf L).card = 3 := by
    intro L hL
    dsimp [crossOf]
    rw [Finset.card_product, (h13 L hL).1, (h13 L hL).2]
  have hsub : B'.biUnion crossOf ⊆ SA ×ˢ SB := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  calc
    3 * B'.card = ∑ L ∈ B', (crossOf L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion crossOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (SA ×ˢ SB).card := Finset.card_le_card hsub
    _ = SA.card * SB.card := Finset.card_product SA SB

lemma fan_body_disjoint {S SA SB : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hAB : Disjoint SA SB)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {a : ℝ²} (ha : a ∈ SA)
    {L₁ L₂ : AffineSubspace ℝ ℝ²} (hL₁ : L₁ ∈ B') (hL₂ : L₂ ∈ B')
    (hne : L₁ ≠ L₂) (ha₁ : a ∈ L₁) (ha₂ : a ∈ L₂) :
    Disjoint (SB.filter (fun p => p ∈ L₁)) (SB.filter (fun p => p ∈ L₂)) := by
  refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
  have haq : a ≠ q := fun heq =>
    Finset.disjoint_left.mp hAB ha (heq ▸ (Finset.mem_filter.mp hq1).1)
  have e1 := line_through (hB' L₁ hL₁) ha₁ (Finset.mem_filter.mp hq1).2 haq
  have e2 := line_through (hB' L₂ hL₂) ha₂ (Finset.mem_filter.mp hq2).2 haq
  exact hne (e1.symm.trans e2)

lemma fan_body_card_bound {S SA SB : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hAB : Disjoint SA SB)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hSB3 : ∀ L ∈ B', (SB.filter (fun p => p ∈ L)).card = 3)
    {a : ℝ²} (ha : a ∈ SA) :
    3 * (B'.filter (fun L => a ∈ L)).card ≤ SB.card := by
  let Fa := B'.filter (fun L => a ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => SB.filter (fun p => p ∈ L)
  have hdisj : (Fa : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    exact fan_body_disjoint hAB hB' ha
      (Finset.mem_filter.mp hL1).1 (Finset.mem_filter.mp hL2).1 hne
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hL2).2
  have hcard3 : ∀ L ∈ Fa, (fib L).card = 3 :=
    fun L hL => hSB3 L (Finset.mem_filter.mp hL).1
  have hsub : Fa.biUnion fib ⊆ SB := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqL).1
  calc
    3 * Fa.card = ∑ L ∈ Fa, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Fa.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ SB.card := Finset.card_le_card hsub

lemma body_ray_bound {S SA SB : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hAB : Disjoint SA SB)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hSA1 : ∀ L ∈ B', (SA.filter (fun p => p ∈ L)).card = 1)
    {b : ℝ²} (hb : b ∈ SB) :
    (B'.filter (fun L => b ∈ L)).card ≤ SA.card := by
  let Fb := B'.filter (fun L => b ∈ L)
  let hfib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => SA.filter (fun p => p ∈ L)
  have hdisj : (Fb : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint hfib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
    have hab : a ≠ b := fun heq =>
      Finset.disjoint_left.mp hAB (Finset.mem_filter.mp ha1).1 (heq ▸ hb)
    have e1 := line_through (hB' L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp hL1).2 hab
    have e2 := line_through (hB' L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp ha2).2 (Finset.mem_filter.mp hL2).2 hab
    exact hne (e1.symm.trans e2)
  have hcard1 : ∀ L ∈ Fb, (hfib L).card = 1 :=
    fun L hL => hSA1 L (Finset.mem_filter.mp hL).1
  have hsub : Fb.biUnion hfib ⊆ SA := by
    intro a ha
    obtain ⟨L, _, haL⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp haL).1
  calc
    Fb.card = ∑ L ∈ Fb, (hfib L).card := by
      rw [Finset.sum_congr rfl hcard1, Finset.sum_const, smul_eq_mul, mul_one]
    _ = (Fb.biUnion hfib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ SA.card := Finset.card_le_card hsub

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
    filter_upwards [eventually_ge_atTop (max 1 N₀)] with n large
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
      have hS1 : 1 ≤ S.card := sc ▸ (le_max_left 1 N₀).trans large
      have hSN₀ : N₀ ≤ S.card := sc ▸ (le_max_right 1 N₀).trans large
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      obtain ⟨SA, SB, B', hSAS, hSBS, hAB, hB'B, hB'card, hB'13, hB'deg⟩ :=
        h1 S B ε ep hB_4 hgt.le
      have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => hB_mem L (hB'B hL)
      have hB'_pos : 0 < B'.card := by
        have hpos_r : (0 : ℝ) < (B'.card : ℝ) := by
          have : (0 : ℝ) < (ε / 8) * (S.card : ℝ) ^ 2 := by positivity
          linarith
        exact_mod_cast hpos_r
      obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hB'_pos
      have hSA_ne : SA.Nonempty := by
        have hc1 := (hB'13 L₀ hL₀).1
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (SA.filter (fun p => p ∈ L₀)).card)
        exact ⟨a₀, (Finset.mem_filter.mp ha₀).1⟩
      have hSB_ne : SB.Nonempty := by
        have hc3 := (hB'13 L₀ hL₀).2
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < (SB.filter (fun p => p ∈ L₀)).card)
        exact ⟨b₀, (Finset.mem_filter.mp hb₀).1⟩
      have hfan : ∀ a ∈ SA,
          3 * (B'.filter (fun L => a ∈ L)).card ≤ SB.card ∧
          ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → a ∈ L₁ → a ∈ L₂ →
            Disjoint (SB.filter (fun p => p ∈ L₁)) (SB.filter (fun p => p ∈ L₂)) :=
        fun a ha => ⟨fan_body_card_bound hAB hB'_mem (fun L hL => (hB'13 L hL).2) ha,
          fun L₁ hL₁ L₂ hL₂ hne ha₁ ha₂ => fan_body_disjoint hAB hB'_mem ha hL₁ hL₂ hne ha₁ ha₂⟩
      have hray : ∀ b ∈ SB, (B'.filter (fun L => b ∈ L)).card ≤ SA.card :=
        fun b hb => body_ray_bound hAB hB'_mem (fun L hL => (hB'13 L hL).1) hb
      have hSA_floor : (ε / 8) * (S.card : ℝ) ≤ (SA.card : ℝ) := by
        obtain ⟨b₀, hb₀⟩ := hSB_ne
        have hdeg0 := hB'deg b₀ (Finset.mem_union_right _ hb₀)
        have hle0 : ((B'.filter (fun L => b₀ ∈ L)).card : ℝ) ≤ (SA.card : ℝ) := by
          exact_mod_cast hray b₀ hb₀
        linarith
      have hSB_floor : (3 * ε / 8) * (S.card : ℝ) ≤ (SB.card : ℝ) := by
        obtain ⟨a₀, ha₀⟩ := hSA_ne
        have hdeg0 := hB'deg a₀ (Finset.mem_union_left _ ha₀)
        have hle0 : 3 * ((B'.filter (fun L => a₀ ∈ L)).card : ℝ) ≤ (SB.card : ℝ) := by
          exact_mod_cast (hfan a₀ ha₀).1
        linarith
      have hSB_pack := body_triple_packing hB'_mem (fun L hL => (hB'13 L hL).2)
      have hAB_pack := head_body_pair_packing hAB hB'_mem hB'13
      exact hN₀ S SA SB B B' hSN₀ hnc hB_iff hpair hgt hSAS hSBS hAB hB'B hB'card
        hSA_floor hSB_floor hSB_pack hAB_pack hB'13 hB'deg hfan hray
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R25
