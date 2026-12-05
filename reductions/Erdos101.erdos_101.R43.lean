import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R43 of Erdős Problem 101

/-!
# Stewart–Apollonius Squared-Distance Law and Universal Four-Point Distance Syzygy (`R43`)

We reduce Erdős Problem 101 via **Stewart's Theorem (1746)** and the **universal four-point
squared-distance linear syzygy** along every ordered four-point line `L ∈ B`:

1. **Intrinsic Betweenness `(0 < λ₁ < λ₂ < 1)`, Stewart's Law, & Four-Distance Syzygy (`H1`)**:
   for every finite planar set `S` and `B` with `∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)`,
   there exist ordered point maps `q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²` and barycentric ratios
   `lam₁ lam₂ : AffineSubspace ℝ ℝ² → ℝ` such that for every `L ∈ B`:
   - **(Exact Ordered Partition of `S ∩ L`)**:
     `S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L}`, `0 < lam₁ L`, `lam₁ L < lam₂ L`,
     `lam₂ L < 1`, `AffineMap.lineMap (q₀ L) (q₃ L) (lam₁ L) = q₁ L`,
     `AffineMap.lineMap (q₀ L) (q₃ L) (lam₂ L) = q₂ L`, and
     `0 < (q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2`;
   - **(Stewart–Apollonius Squared-Distance Identities from Arbitrary Apex `z ∈ ℝ²`)**:
     for every `z : ℝ²` and each interior point `(q_i, λ_i)` (`i ∈ {1, 2}`),
     `‖q_i - z‖² = (1 - λ_i) * ‖q₀ - z‖² + λ_i * ‖q₃ - z‖² - λ_i * (1 - λ_i) * ‖q₃ - q₀‖²`;
   - **(Universal Apex-Free Four-Distance Syzygy)**:
     eliminating `‖q₃ - q₀‖²` yields, for **every** `z : ℝ²` simultaneously, an exact linear
     relation among the four squared Euclidean distances from `z` to `(q₀ L, q₁ L, q₂ L, q₃ L)`:
     `lam₂ L * (1 - lam₂ L) *
       ((1 - lam₁ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
         lam₁ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
         ((q₁ L 0 - z 0) ^ 2 + (q₁ L 1 - z 1) ^ 2)) =
      lam₁ L * (1 - lam₁ L) *
       ((1 - lam₂ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
         lam₂ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
         ((q₂ L 0 - z 0) ^ 2 + (q₂ L 1 - z 1) ^ 2))`.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Stewart Squared-Distance Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles `1 / 12 ≤ ε`, reducing `0 < ε < 1 / 12` to five-free sets
   equipped with the Stewart–Apollonius squared-distance framework `(q₀, q₁, q₂, q₃, lam₁, lam₂)`.
-/

namespace OMA.R_Erdos101_erdos_101_R43

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Ordered four-point decomposition `(q₀, q₁, q₂, q₃)` with `0 < lam₁ < lam₂ < 1`, exact
Stewart–Apollonius squared-distance identities from every apex `z ∈ ℝ²`, and universal four-distance
linear syzygy across `B`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²) (lam₁ lam₂ : AffineSubspace ℝ ℝ² → ℝ),
      ∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        0 < lam₁ L ∧ lam₁ L < lam₂ L ∧ lam₂ L < 1 ∧
        AffineMap.lineMap (q₀ L) (q₃ L) (lam₁ L) = q₁ L ∧
        AffineMap.lineMap (q₀ L) (q₃ L) (lam₂ L) = q₂ L ∧
        0 < (q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2 ∧
        (∀ z : ℝ²,
          ((q₁ L 0 - z 0) ^ 2 + (q₁ L 1 - z 1) ^ 2 =
            (1 - lam₁ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
              lam₁ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
              lam₁ L * (1 - lam₁ L) * ((q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2)) ∧
          ((q₂ L 0 - z 0) ^ 2 + (q₂ L 1 - z 1) ^ 2 =
            (1 - lam₂ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
              lam₂ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
              lam₂ L * (1 - lam₂ L) * ((q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2)) ∧
          (lam₂ L * (1 - lam₂ L) *
              ((1 - lam₁ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
                lam₁ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
                ((q₁ L 0 - z 0) ^ 2 + (q₁ L 1 - z 1) ^ 2)) =
            lam₁ L * (1 - lam₁ L) *
              ((1 - lam₂ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
                lam₂ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
                ((q₂ L 0 - z 0) ^ 2 + (q₂ L 1 - z 1) ^ 2))))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with the Stewart–Apollonius ordered four-point squared-distance
laws along `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²) (lam₁ lam₂ : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        0 < lam₁ L ∧ lam₁ L < lam₂ L ∧ lam₂ L < 1 ∧
        AffineMap.lineMap (q₀ L) (q₃ L) (lam₁ L) = q₁ L ∧
        AffineMap.lineMap (q₀ L) (q₃ L) (lam₂ L) = q₂ L ∧
        0 < (q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2 ∧
        (∀ z : ℝ²,
          ((q₁ L 0 - z 0) ^ 2 + (q₁ L 1 - z 1) ^ 2 =
            (1 - lam₁ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
              lam₁ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
              lam₁ L * (1 - lam₁ L) * ((q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2)) ∧
          ((q₂ L 0 - z 0) ^ 2 + (q₂ L 1 - z 1) ^ 2 =
            (1 - lam₂ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
              lam₂ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
              lam₂ L * (1 - lam₂ L) * ((q₃ L 0 - q₀ L 0) ^ 2 + (q₃ L 1 - q₀ L 1) ^ 2)) ∧
          (lam₂ L * (1 - lam₂ L) *
              ((1 - lam₁ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
                lam₁ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
                ((q₁ L 0 - z 0) ^ 2 + (q₁ L 1 - z 1) ^ 2)) =
            lam₁ L * (1 - lam₁ L) *
              ((1 - lam₂ L) * ((q₀ L 0 - z 0) ^ 2 + (q₀ L 1 - z 1) ^ 2) +
                lam₂ L * ((q₃ L 0 - z 0) ^ 2 + (q₃ L 1 - z 1) ^ 2) -
                ((q₂ L 0 - z 0) ^ 2 + (q₂ L 1 - z 1) ^ 2))))) →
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
    filter_upwards [eventually_ge_atTop N₀] with n large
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
      have hSN₀ : N₀ ≤ S.card := sc ▸ large
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      obtain ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, hstew⟩ := h1 S B hB_mem
      exact hN₀ S B q₀ q₁ q₂ q₃ lam₁ lam₂ hSN₀ hnc hB_iff hpair hgt hstew
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R43
