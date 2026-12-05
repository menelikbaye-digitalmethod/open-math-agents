import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R32 of Erdős Problem 101

/-!
# Intrinsic Endpoint-Interior Split, Quadratic-Potential Convexity, and Heavy Straddling Core (`R32`)

We reduce Erdős Problem 101 via the intrinsic decomposition of every four-point line `S ∩ L` into
its two outer endpoints `Ends L` and its two strictly straddled interior points `IntPts L`, coupled
with strict convexity of shifted quadratic potentials `‖x - c‖²`:

1. **Intrinsic `(Ends L, IntPts L)` Decomposition & Strict Quadratic Convexity (`H1`)**:
   every `L ∈ B` splits into disjoint `2`-element sets `Ends L = {e₀, e₁}` and `IntPts L` with
   `Ends L ∪ IntPts L = S ∩ L`, where each `q ∈ IntPts L` lies strictly on `openSegment ℝ e₀ e₁`
   (`0 < t < 1`, `lineMap e₀ e₁ t = q`) and strictly below `max(‖e₀ - c‖², ‖e₁ - c‖²)` for every
   center `c ∈ ℝ²`.
2. **Exact `(2|B|, 2|B|)` Incidence Balance, Extreme Zero-Interior Vertices, & Heavy Interior Core**:
   from `H1` we prove unconditionally:
   - `12 * |B| ≤ |S| * (|S| - 1)` (closing all `1 / 12 ≤ ε` unconditionally),
   - `∑_{p ∈ S} deg_end(p) = 2 * |B|` and `∑_{p ∈ S} deg_int(p) = 2 * |B|`,
   - for every center `c ∈ ℝ²`, `S` contains an extreme vertex `p_ext ∈ S` with `deg_int(p_ext) = 0`,
   - Markov / degree-ceiling extraction yields `I_core ⊆ S` of size `3 * ε * |S| < |I_core|` every
     vertex of which is strictly straddled as an interior point on at least `ε * |S|` lines of `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R32

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Intrinsic `(2, 2)` endpoint-interior partition on four-point lines with strict open-segment
betweenness and universal shifted-quadratic domination `‖q - c‖² < max(‖e₀ - c‖², ‖e₁ - c‖²)`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (Ends IntPts : AffineSubspace ℝ ℝ² → Finset ℝ²),
      ∀ L ∈ B,
        (Ends L).card = 2 ∧
        (IntPts L).card = 2 ∧
        Disjoint (Ends L) (IntPts L) ∧
        Ends L ∪ IntPts L = S.filter (fun p => p ∈ L) ∧
        ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ Ends L = {e₀, e₁} ∧
          (∀ q ∈ IntPts L, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q) ∧
          (∀ (c : ℝ²) (q : ℝ²), q ∈ IntPts L →
            (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
              max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                  ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free `S` carries
`ε * |S|² < |B|` together with the `(Ends, IntPts)` quadratic-convexity partition, zero-interior
extreme vertices for every center `c ∈ ℝ²`, and a heavy straddling-interior core `I_core ⊆ S` of
size `3 * ε * |S| < |I_core|` with minimum interior degree `≥ ε * |S|`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S I_core : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (Ends IntPts : AffineSubspace ℝ ℝ² → Finset ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ L ∈ B,
        (Ends L).card = 2 ∧
        (IntPts L).card = 2 ∧
        Disjoint (Ends L) (IntPts L) ∧
        Ends L ∪ IntPts L = S.filter (fun p => p ∈ L) ∧
        ∃ e₀ e₁ : ℝ², e₀ ≠ e₁ ∧ Ends L = {e₀, e₁} ∧
          (∀ q ∈ IntPts L, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap e₀ e₁ t = q) ∧
          (∀ (c : ℝ²) (q : ℝ²), q ∈ IntPts L →
            (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 <
              max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                  ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2))) →
      ∑ p ∈ S, (B.filter (fun L => p ∈ Ends L)).card = 2 * B.card →
      ∑ p ∈ S, (B.filter (fun L => p ∈ IntPts L)).card = 2 * B.card →
      (∀ c : ℝ², ∃ p_ext ∈ S,
        (∀ x ∈ S, (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤
          (p_ext 0 - c 0) ^ 2 + (p_ext 1 - c 1) ^ 2) ∧
        (B.filter (fun L => p_ext ∈ IntPts L)).card = 0) →
      I_core ⊆ S →
      3 * ε * (S.card : ℝ) < (I_core.card : ℝ) →
      (∀ p ∈ I_core, ε * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ IntPts L)).card : ℝ)) →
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

lemma sum_two_pt_incidences {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    {F : AffineSubspace ℝ ℝ² → Finset ℝ²}
    (hsub : ∀ L ∈ B, F L ⊆ S) (hcard2 : ∀ L ∈ B, (F L).card = 2) :
    ∑ p ∈ S, (B.filter (fun L => p ∈ F L)).card = 2 * B.card := by
  have h1 : ∑ p ∈ S, (B.filter (fun L => p ∈ F L)).card =
      ∑ p ∈ S, ∑ L ∈ B, (if p ∈ F L then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ L ∈ B, (∑ p ∈ S, if p ∈ F L then (1 : ℕ) else 0) = 2 := by
    intro L hLB
    rw [← Finset.card_filter]
    have hfeq : S.filter (fun p => p ∈ F L) = F L := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub L hLB h, h⟩⟩
    rw [hfeq, hcard2 L hLB]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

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
        fun L hL => hfin.mem_toFinset.mp hL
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
    let N₁ : ℕ := max N₀ 1
    filter_upwards [eventually_ge_atTop N₁] with n large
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
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      by_contra! hgt
      change ε * (n : ℝ) ^ 2 < (B.card : ℝ) at hgt
      rw [← sc] at hgt
      have hSN₁ : N₁ ≤ S.card := sc ▸ large
      have hSN₀ : N₀ ≤ S.card := (le_max_left _ _).trans hSN₁
      have hS_pos : 1 ≤ S.card := (le_max_right _ _).trans hSN₁
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      obtain ⟨Ends, IntPts, hSplit⟩ := h1 S B hB_mem
      have hEnds_sub : ∀ L ∈ B, Ends L ⊆ S := by
        intro L hLB p hp
        have hu := (hSplit L hLB).2.2.2.1
        have hm : p ∈ Ends L ∪ IntPts L := Finset.mem_union_left _ hp
        rw [hu] at hm
        exact (Finset.mem_filter.mp hm).1
      have hInt_sub : ∀ L ∈ B, IntPts L ⊆ S := by
        intro L hLB p hp
        have hu := (hSplit L hLB).2.2.2.1
        have hm : p ∈ Ends L ∪ IntPts L := Finset.mem_union_right _ hp
        rw [hu] at hm
        exact (Finset.mem_filter.mp hm).1
      have hSumEnds : ∑ p ∈ S, (B.filter (fun L => p ∈ Ends L)).card = 2 * B.card :=
        sum_two_pt_incidences hEnds_sub (fun L hLB => (hSplit L hLB).1)
      have hSumInt : ∑ p ∈ S, (B.filter (fun L => p ∈ IntPts L)).card = 2 * B.card :=
        sum_two_pt_incidences hInt_sub (fun L hLB => (hSplit L hLB).2.1)
      have hExtreme : ∀ c : ℝ², ∃ p_ext ∈ S,
          (∀ x ∈ S, (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤
            (p_ext 0 - c 0) ^ 2 + (p_ext 1 - c 1) ^ 2) ∧
          (B.filter (fun L => p_ext ∈ IntPts L)).card = 0 := by
        intro c
        obtain ⟨p_ext, hpS, hp_max⟩ :=
          Finset.exists_max_image S (fun x : ℝ² => (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) hS_ne
        refine ⟨p_ext, hpS, hp_max, Finset.card_eq_zero.mpr ?_⟩
        ext L
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hLB hpInt
        obtain ⟨_, _, _, _, e₀, e₁, _, hEnds_eq, _, hdom⟩ := hSplit L hLB
        have he0S : e₀ ∈ S := hEnds_sub L hLB (by rw [hEnds_eq]; simp)
        have he1S : e₁ ∈ S := hEnds_sub L hLB (by rw [hEnds_eq]; simp)
        have hlt := hdom c p_ext hpInt
        have hle_max :
            max ((e₀ 0 - c 0) ^ 2 + (e₀ 1 - c 1) ^ 2)
                ((e₁ 0 - c 0) ^ 2 + (e₁ 1 - c 1) ^ 2) ≤
              (p_ext 0 - c 0) ^ 2 + (p_ext 1 - c 1) ^ 2 :=
          max_le (hp_max e₀ he0S) (hp_max e₁ he1S)
        linarith
      let degI : ℝ² → ℕ := fun p => (B.filter (fun L => p ∈ IntPts L)).card
      let I_core := S.filter (fun p => ε * (S.card : ℝ) ≤ (degI p : ℝ))
      let I_low := S.filter (fun p => ¬ (ε * (S.card : ℝ) ≤ (degI p : ℝ)))
      have hpart_sum :
          (∑ p ∈ I_core, (degI p : ℝ)) + (∑ p ∈ I_low, (degI p : ℝ)) = 2 * (B.card : ℝ) := by
        have hnat := Finset.sum_filter_add_sum_filter_not S
          (fun p => ε * (S.card : ℝ) ≤ (degI p : ℝ)) degI
        have hcast :
            (∑ p ∈ I_core, (degI p : ℝ)) + (∑ p ∈ I_low, (degI p : ℝ)) =
              ∑ p ∈ S, (degI p : ℝ) := by exact_mod_cast hnat
        have htot : (∑ p ∈ S, (degI p : ℝ)) = 2 * (B.card : ℝ) := by exact_mod_cast hSumInt
        exact hcast.trans htot
      have hlow_ub : ∑ p ∈ I_low, (degI p : ℝ) ≤ ε * (S.card : ℝ) ^ 2 := by
        have h1 : ∑ p ∈ I_low, (degI p : ℝ) ≤ ∑ _p ∈ I_low, (ε * (S.card : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hnot := (Finset.mem_filter.mp hp).2
          linarith
        have hcard_low : (I_low.card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 : (I_low.card : ℝ) * (ε * (S.card : ℝ)) ≤ (S.card : ℝ) * (ε * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_low (mul_nonneg ep.le hS_pos_r.le)
        nlinarith
      have hcore_ub : 3 * ∑ p ∈ I_core, (degI p : ℝ) ≤ (I_core.card : ℝ) * (S.card : ℝ) := by
        have hdeg_le : ∀ p ∈ I_core, 3 * degI p ≤ S.card := by
          intro p hp
          have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
          have hsub_f : B.filter (fun L => p ∈ IntPts L) ⊆ B.filter (fun L => p ∈ L) := by
            intro L hL
            obtain ⟨hLB, hpI⟩ := Finset.mem_filter.mp hL
            have hu := (hSplit L hLB).2.2.2.1
            have hm : p ∈ Ends L ∪ IntPts L := Finset.mem_union_right _ hpI
            rw [hu] at hm
            exact Finset.mem_filter.mpr ⟨hLB, (Finset.mem_filter.mp hm).2⟩
          have hc_le : degI p ≤ (B.filter (fun L => p ∈ L)).card := Finset.card_le_card hsub_f
          have hpenc := pencil_bound hB_mem hpS
          omega
        have hsum_nat : 3 * ∑ p ∈ I_core, degI p ≤ I_core.card * S.card := by
          calc
            3 * ∑ p ∈ I_core, degI p = ∑ p ∈ I_core, 3 * degI p := Finset.mul_sum _ _ _
            _ ≤ ∑ _p ∈ I_core, S.card := Finset.sum_le_sum hdeg_le
            _ = I_core.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
        exact_mod_cast hsum_nat
      have h3eS2_lt : 3 * ε * (S.card : ℝ) * (S.card : ℝ) <
          (I_core.card : ℝ) * (S.card : ℝ) := by
        nlinarith
      have hIcore_lb : 3 * ε * (S.card : ℝ) < (I_core.card : ℝ) :=
        lt_of_mul_lt_mul_right h3eS2_lt hS_pos_r.le
      exact hN₀ S I_core B Ends IntPts hSN₀ hnc hB_iff hpair hgt hSplit
        hSumEnds hSumInt hExtreme (Finset.filter_subset _ S) hIcore_lb
        (fun p hp => (Finset.mem_filter.mp hp).2)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R32
