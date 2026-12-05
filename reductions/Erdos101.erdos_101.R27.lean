import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R27 of Erdős Problem 101

/-!
# `(1, 1, 2)` Bipolar Chord-Matching Decomposition and Ruzsa–Szemerédi Induced-Matching Core (`R27`)

We reduce `Erdos101.erdos_101` via 3-partite `(1, 1, 2)` bipolar chord-matching regularization
`(PL, PR, C, B')`, realizing a dense subset `B' ⊆ B` simultaneously as a simple bipartite graph on
`PL × PR` and as a linear family of vertex-disjoint chord matchings on `C`:

1. **Sharp `1 / 12 ≤ ε` Steiner Cutoff (`n ≥ 0`)**:
   disjoint ordered-pair packing settles all `1 / 12 ≤ ε` unconditionally for every `n`.
2. **Weighted `(1/4, 1/4, 1/2)` `(1, 1, 2)` Core (`H1`) & Dual Simple-Graph Realization**:
   `H1` extracts pairwise disjoint `PL, PR, C ⊆ S` and `B' ⊆ B` at density `3 * ε / 32` with
   minimum degree `≥ (3 * ε / 32) * |S|` on `PL ∪ PR ∪ C`. Unconditionally:
   - `B'` injects into `PL × PR` (`|B'| ≤ |PL| * |PR|`),
   - `B'` injects as unordered chords into `C` (`2 * |B'| ≤ |C| * (|C| - 1)`).
3. **Dual Vertex-Disjoint Chord Matchings on `C` & Linear Part Floors**:
   for every left pole `x ∈ PL` (and symmetrically every right pole `y ∈ PR`), the `B'`-lines
   through `x` cut pairwise vertex-disjoint 2-element chords in `C`, forming a matching of size
   `deg_{B'}(x) ≥ (3 * ε / 32) * |S|` inside `C` and forcing `(3 * ε / 16) * |S| ≤ |C|`, alongside
   `(3 * ε / 32) * |S| ≤ |PL|` and `(3 * ε / 32) * |S| ≤ |PR|`.
-/

namespace OMA.R_Erdos101_erdos_101_R27

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Quantitative `(1, 1, 2)` 3-partite bipolar-chord regularization and minimum-degree pruning
(`3 * η / 32`) on any dense four-uniform line hypergraph `(S, B)`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
    0 < η →
    (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
    η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
    ∃ (PL PR C : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      PL ⊆ S ∧ PR ⊆ S ∧ C ⊆ S ∧
      Disjoint PL PR ∧ Disjoint PL C ∧ Disjoint PR C ∧ B' ⊆ B ∧
      (3 * η / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (PL.filter (fun p => p ∈ L)).card = 1 ∧
        (PR.filter (fun p => p ∈ L)).card = 1 ∧
        (C.filter (fun p => p ∈ L)).card = 2) ∧
      (∀ p ∈ PL ∪ PR ∪ C,
        (3 * η / 32) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, there are no arbitrarily large five-free
planar point sets carrying `ε * |S|² < |B|` and a `(1, 1, 2)` bipolar chord-matching core
`(PL, PR, C, B')` at density `3 * ε / 32` with simple bipartite pole-graph packing `|B'| ≤ |PL||PR|`,
simple chord packing `2 |B'| ≤ |C|(|C| - 1)`, and dual vertex-disjoint chord matchings on `C`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S PL PR C : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      PL ⊆ S → PR ⊆ S → C ⊆ S →
      Disjoint PL PR → Disjoint PL C → Disjoint PR C → B' ⊆ B →
      (3 * ε / 32) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      (3 * ε / 32) * (S.card : ℝ) ≤ (PL.card : ℝ) →
      (3 * ε / 32) * (S.card : ℝ) ≤ (PR.card : ℝ) →
      (3 * ε / 16) * (S.card : ℝ) ≤ (C.card : ℝ) →
      B'.card ≤ PL.card * PR.card →
      2 * B'.card ≤ C.card * (C.card - 1) →
      (∀ L ∈ B',
        (PL.filter (fun p => p ∈ L)).card = 1 ∧
        (PR.filter (fun p => p ∈ L)).card = 1 ∧
        (C.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ PL ∪ PR ∪ C,
        (3 * ε / 32) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ x ∈ PL ∪ PR,
        2 * (B'.filter (fun L => x ∈ L)).card ≤ C.card ∧
        ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → x ∈ L₁ → x ∈ L₂ →
          Disjoint (C.filter (fun p => p ∈ L₁)) (C.filter (fun p => p ∈ L₂))) →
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

lemma pole_graph_packing {S PL PR : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hLR : Disjoint PL PR)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h11 : ∀ L ∈ B',
      (PL.filter (fun p => p ∈ L)).card = 1 ∧
      (PR.filter (fun p => p ∈ L)).card = 1) :
    B'.card ≤ PL.card * PR.card := by
  let edgeOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (PL.filter (fun p => p ∈ L)) ×ˢ (PR.filter (fun q => q ∈ L))
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint edgeOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hLR (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard1 : ∀ L ∈ B', (edgeOf L).card = 1 := by
    intro L hL; dsimp [edgeOf]; rw [Finset.card_product, (h11 L hL).1, (h11 L hL).2]
  have hsub : B'.biUnion edgeOf ⊆ PL ×ˢ PR := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  calc
    B'.card = ∑ L ∈ B', (edgeOf L).card := by
      rw [Finset.sum_congr rfl hcard1, Finset.sum_const, smul_eq_mul, mul_one]
    _ = (B'.biUnion edgeOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (PL ×ˢ PR).card := Finset.card_le_card hsub
    _ = PL.card * PR.card := Finset.card_product PL PR

lemma chord_graph_packing {S C : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hC2 : ∀ L ∈ B', (C.filter (fun p => p ∈ L)).card = 2) :
    2 * B'.card ≤ C.card * (C.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (C.filter (fun p => p ∈ L)).offDiag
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
  have hcard2 : ∀ L ∈ B', (pairsOf L).card = 2 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, hC2 L hL]
  have hsub : B'.biUnion pairsOf ⊆ C.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    2 * B'.card = ∑ L ∈ B', (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ C.offDiag.card := Finset.card_le_card hsub
    _ = C.card * C.card - C.card := C.offDiag_card
    _ = C.card * (C.card - 1) := (Nat.mul_sub_one C.card C.card).symm

lemma pole_chord_matching {S X C : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hXC : Disjoint X C)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hC2 : ∀ L ∈ B', (C.filter (fun p => p ∈ L)).card = 2)
    {x : ℝ²} (hx : x ∈ X) :
    2 * (B'.filter (fun L => x ∈ L)).card ≤ C.card ∧
    ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → x ∈ L₁ → x ∈ L₂ →
      Disjoint (C.filter (fun p => p ∈ L₁)) (C.filter (fun p => p ∈ L₂)) := by
  have hdisj_pair : ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → x ∈ L₁ → x ∈ L₂ →
      Disjoint (C.filter (fun p => p ∈ L₁)) (C.filter (fun p => p ∈ L₂)) := by
    intro L1 hL1 L2 hL2 hne hx1 hx2
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    have hxq : x ≠ q := fun heq =>
      Finset.disjoint_left.mp hXC hx (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hB' L1 hL1) hx1 (Finset.mem_filter.mp hq1).2 hxq
    have e2 := line_through (hB' L2 hL2) hx2 (Finset.mem_filter.mp hq2).2 hxq
    exact hne (e1.symm.trans e2)
  refine ⟨?_, hdisj_pair⟩
  let Fx := B'.filter (fun L => x ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => C.filter (fun p => p ∈ L)
  have hpw : (Fx : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 h1 L2 h2 hne
    exact hdisj_pair L1 (Finset.mem_filter.mp h1).1 L2 (Finset.mem_filter.mp h2).1 hne
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard2 : ∀ L ∈ Fx, (fib L).card = 2 := fun L hL => hC2 L (Finset.mem_filter.mp hL).1
  have hsub : Fx.biUnion fib ⊆ C := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqL).1
  calc
    2 * Fx.card = ∑ L ∈ Fx, (fib L).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Fx.biUnion fib).card := (Finset.card_biUnion hpw).symm
    _ ≤ C.card := Finset.card_le_card hsub

lemma pole_partner_bound {S X Y : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hXY : Disjoint X Y)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hY1 : ∀ L ∈ B', (Y.filter (fun p => p ∈ L)).card = 1)
    {x : ℝ²} (hx : x ∈ X) :
    (B'.filter (fun L => x ∈ L)).card ≤ Y.card := by
  let Fx := B'.filter (fun L => x ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => Y.filter (fun p => p ∈ L)
  have hpw : (Fx : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 h1 L2 h2 hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
    have hxy : x ≠ y := fun heq =>
      Finset.disjoint_left.mp hXY hx (heq ▸ (Finset.mem_filter.mp hy1).1)
    have e1 := line_through (hB' L1 (Finset.mem_filter.mp h1).1)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hy1).2 hxy
    have e2 := line_through (hB' L2 (Finset.mem_filter.mp h2).1)
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hy2).2 hxy
    exact hne (e1.symm.trans e2)
  have hcard1 : ∀ L ∈ Fx, (fib L).card = 1 := fun L hL => hY1 L (Finset.mem_filter.mp hL).1
  have hsub : Fx.biUnion fib ⊆ Y := by
    intro y hy
    obtain ⟨L, _, hyL⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hyL).1
  calc
    Fx.card = ∑ L ∈ Fx, (fib L).card := by
      rw [Finset.sum_congr rfl hcard1, Finset.sum_const, smul_eq_mul, mul_one]
    _ = (Fx.biUnion fib).card := (Finset.card_biUnion hpw).symm
    _ ≤ Y.card := Finset.card_le_card hsub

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
      obtain ⟨PL, PR, C, B', hPLS, hPRS, hCS, hLR, hLC, hRC, hB'B, hB'card, hB'112, hB'deg⟩ :=
        h1 S B ε ep hB_4 hgt.le
      have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => hB_mem L (hB'B hL)
      have hB'_pos : 0 < B'.card := by
        have hpos_r : (0 : ℝ) < (B'.card : ℝ) := by
          have : (0 : ℝ) < (3 * ε / 32) * (S.card : ℝ) ^ 2 := by positivity
          linarith
        exact_mod_cast hpos_r
      obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hB'_pos
      have hPL_ne : PL.Nonempty := by
        have hc1 := (hB'112 L₀ hL₀).1
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (PL.filter (fun p => p ∈ L₀)).card)
        exact ⟨x₀, (Finset.mem_filter.mp hx₀).1⟩
      have hPR_ne : PR.Nonempty := by
        have hc1 := (hB'112 L₀ hL₀).2.1
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (PR.filter (fun p => p ∈ L₀)).card)
        exact ⟨y₀, (Finset.mem_filter.mp hy₀).1⟩
      have hmatch : ∀ x ∈ PL ∪ PR,
          2 * (B'.filter (fun L => x ∈ L)).card ≤ C.card ∧
          ∀ L₁ ∈ B', ∀ L₂ ∈ B', L₁ ≠ L₂ → x ∈ L₁ → x ∈ L₂ →
            Disjoint (C.filter (fun p => p ∈ L₁)) (C.filter (fun p => p ∈ L₂)) := by
        intro x hx
        exact pole_chord_matching (Finset.disjoint_union_left.mpr ⟨hLC, hRC⟩) hB'_mem
          (fun L hL => (hB'112 L hL).2.2) hx
      have hPL_floor : (3 * ε / 32) * (S.card : ℝ) ≤ (PL.card : ℝ) := by
        obtain ⟨y₀, hy₀⟩ := hPR_ne
        have hdeg0 := hB'deg y₀ (Finset.mem_union_left _ (Finset.mem_union_right _ hy₀))
        have hle0 : ((B'.filter (fun L => y₀ ∈ L)).card : ℝ) ≤ (PL.card : ℝ) := by
          exact_mod_cast pole_partner_bound hLR.symm hB'_mem (fun L hL => (hB'112 L hL).1) hy₀
        linarith
      have hPR_floor : (3 * ε / 32) * (S.card : ℝ) ≤ (PR.card : ℝ) := by
        obtain ⟨x₀, hx₀⟩ := hPL_ne
        have hdeg0 := hB'deg x₀ (Finset.mem_union_left _ (Finset.mem_union_left _ hx₀))
        have hle0 : ((B'.filter (fun L => x₀ ∈ L)).card : ℝ) ≤ (PR.card : ℝ) := by
          exact_mod_cast pole_partner_bound hLR hB'_mem (fun L hL => (hB'112 L hL).2.1) hx₀
        linarith
      have hC_floor : (3 * ε / 16) * (S.card : ℝ) ≤ (C.card : ℝ) := by
        obtain ⟨x₀, hx₀⟩ := hPL_ne
        have hdeg0 := hB'deg x₀ (Finset.mem_union_left _ (Finset.mem_union_left _ hx₀))
        have hle0 : 2 * ((B'.filter (fun L => x₀ ∈ L)).card : ℝ) ≤ (C.card : ℝ) := by
          exact_mod_cast (hmatch x₀ (Finset.mem_union_left _ hx₀)).1
        linarith
      have hLR_pack := pole_graph_packing hLR hB'_mem
        (fun L hL => ⟨(hB'112 L hL).1, (hB'112 L hL).2.1⟩)
      have hC_pack := chord_graph_packing hB'_mem (fun L hL => (hB'112 L hL).2.2)
      exact hN₀ S PL PR C B B' hSN₀ hnc hB_iff hpair hgt hPLS hPRS hCS hLR hLC hRC hB'B
        hB'card hPL_floor hPR_floor hC_floor hLR_pack hC_pack hB'112 hB'deg hmatch
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R27
