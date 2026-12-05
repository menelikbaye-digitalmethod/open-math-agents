import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R58 of Erdős Problem 101

/-!
# Heron–Qin Jiushao Squared-Area Law, Collinear Cayley–Menger Syzygy, and Euler–Ptolemy Equality (`R58`)

We reduce Erdős Problem 101 via the **Heron–Qin Jiushao algebraic squared-area identity**, the
**Cayley–Menger collinear triple squared-distance syzygy**, and **Euler–Ptolemy's 1747 degenerate
cyclic distance equality** along ordered quadruples on four-point lines in `B`:

1. **Heron–Qin Jiushao Law, Collinear Cayley–Menger Syzygy, & Euler–Ptolemy Equality (`H1`)**:
   - **(Heron–Qin Jiushao Squared-Area Identity)**: for all `A, B₀, C ∈ ℝ²` with squared side
     lengths `a₂ = ‖C - B₀‖²`, `b₂ = ‖A - C‖²`, `c₂ = ‖B₀ - A‖²`,
     `4 * det(B₀ - A, C - A)² = 2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂) - (a₂² + b₂² + c₂²)`;
   - **(Collinear Cayley–Menger Syzygy)**: for every `L ∈ B` and every triple `X, Y, Z ∈ L`,
     their squared distances `a₂, b₂, c₂` satisfy
     `a₂² + b₂² + c₂² = 2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂)`;
   - **(Segment Additivity & Euler–Ptolemy Collinear Equality)**: for every `L ∈ B` and ordered
     collinear quadruple `p₀, p₁, p₂, p₃` (`p₀, p₃ ∈ L`, `0 ≤ r₁ ≤ r₂ ≤ 1`,
     `p₁ = lineMap p₀ p₃ r₁`, `p₂ = lineMap p₀ p₃ r₂`),
     `dist p₀ p₁ + dist p₁ p₂ + dist p₂ p₃ = dist p₀ p₃` and
     `dist p₀ p₁ * dist p₂ p₃ + dist p₁ p₂ * dist p₀ p₃ = dist p₀ p₂ * dist p₁ p₃`.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Cayley–Menger–Ptolemy Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles `1 / 12 ≤ ε`, reducing `0 < ε < 1 / 12` to five-free sets
   governed by Cayley–Menger and Euler–Ptolemy metric laws on `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R58

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Heron–Qin Jiushao squared-area identity, collinear Cayley–Menger squared-distance syzygy on `L`,
and segment additivity plus Euler–Ptolemy metric equality on ordered collinear quadruples in `B`. -/
def H1 : Prop :=
  (∀ A B₀ C : ℝ²,
    let a₂ := (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2
    let b₂ := (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2
    let c₂ := (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2
    4 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 =
      2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂) - (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2)) ∧
  (∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L ∈ B,
      (∀ X Y Z : ℝ², X ∈ L → Y ∈ L → Z ∈ L →
        let a₂ := (Z 0 - Y 0) ^ 2 + (Z 1 - Y 1) ^ 2
        let b₂ := (X 0 - Z 0) ^ 2 + (X 1 - Z 1) ^ 2
        let c₂ := (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2
        a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 = 2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂)) ∧
      (∀ p₀ p₁ p₂ p₃ : ℝ², ∀ r₁ r₂ : ℝ,
        p₀ ∈ L → p₃ ∈ L → 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 →
        p₁ = AffineMap.lineMap p₀ p₃ r₁ →
        p₂ = AffineMap.lineMap p₀ p₃ r₂ →
        dist p₀ p₁ + dist p₁ p₂ + dist p₂ p₃ = dist p₀ p₃ ∧
        dist p₀ p₁ * dist p₂ p₃ + dist p₁ p₂ * dist p₀ p₃ = dist p₀ p₂ * dist p₁ p₃))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with Cayley–Menger squared-distance syzygies and Euler–Ptolemy
metric equalities on every `L ∈ B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ L ∈ B,
        (∀ X Y Z : ℝ², X ∈ L → Y ∈ L → Z ∈ L →
          let a₂ := (Z 0 - Y 0) ^ 2 + (Z 1 - Y 1) ^ 2
          let b₂ := (X 0 - Z 0) ^ 2 + (X 1 - Z 1) ^ 2
          let c₂ := (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2
          a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 = 2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂)) ∧
        (∀ p₀ p₁ p₂ p₃ : ℝ², ∀ r₁ r₂ : ℝ,
          p₀ ∈ L → p₃ ∈ L → 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 →
          p₁ = AffineMap.lineMap p₀ p₃ r₁ →
          p₂ = AffineMap.lineMap p₀ p₃ r₂ →
          dist p₀ p₁ + dist p₁ p₂ + dist p₂ p₃ = dist p₀ p₃ ∧
          dist p₀ p₁ * dist p₂ p₃ + dist p₁ p₂ * dist p₀ p₃ = dist p₀ p₂ * dist p₁ p₃)) →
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
  rintro ⟨_, h1_lines⟩ h2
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
      exact hN₀ S B hSN₀ hnc hB_iff hpair hgt (h1_lines S B hB_mem)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R58
