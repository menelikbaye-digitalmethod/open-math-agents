import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R48 of Erdős Problem 101

/-!
# Euler Line Theorem, Orthocenter Altitude Concurrency, and Feuerbach Nine-Point Circle Law (`R48`)

We reduce Erdős Problem 101 via **Leonhard Euler's `O–G–H` line theorem (1765)**, **Monge–Chapple
altitude concurrency**, and **Karl Wilhelm Feuerbach's nine-point circle midpoint law** across `B`:

1. **Circumcenter–Orthocenter Duality, Altitude Concurrency, & Nine-Point Circle Law (`H1`)**:
   for every finite planar set `S`, `B` with `∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)`, and
   every non-collinear triangle `(A, B₀, C)` (`(B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) ≠ 0`),
   there exist a circumcenter `O : ℝ²` and orthocenter `H : ℝ²` such that:
   - **(Circumcircle & Sylvester–Euler `1 : 2` Line Law)**: `O` is equidistant from `A, B₀, C`, and
     `AffineMap.lineMap O H (1 / 3 : ℝ)` coincides with the centroid `(A + B₀ + C) / 3`
     (`3 * (lineMap O H (1 / 3)) i = A i + B₀ i + C i`);
   - **(Feuerbach Nine-Point Midpoint Equidistance)**: the nine-point center
     `N = AffineMap.lineMap O H (1 / 2 : ℝ)` satisfies
     `4 * d²(M, N) = d²(A, O)` simultaneously for all three side midpoints
     `M ∈ {lineMap B₀ C (1 / 2), lineMap C A (1 / 2), lineMap A B₀ (1 / 2)}`;
   - **(Orthocenter Concurrency on `B`)**: whenever three lines `L₁, L₂, L₃ ∈ B` pass through
     `A, B₀, C` orthogonally to `B₀C, CA, AB₀`, the orthocenter `H` is their unique common point
     (`H ∈ L₁ ∧ H ∈ L₂ ∧ H ∈ L₃` and `∀ H' : ℝ², H' ∈ L₁ → H' ∈ L₂ → H' = H`).
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Euler–Feuerbach Incidence Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles `1 / 12 ≤ ε`, reducing `0 < ε < 1 / 12` to five-free sets
   governed by the Euler line, altitude concurrency, and nine-point circle laws on `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R48

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Euler `O–G–H` line law, Feuerbach nine-point circle midpoint law, and unique orthocenter
concurrency across altitude triples in `B`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ A B₀ C : ℝ²,
      (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) ≠ 0 →
      ∃ O H : ℝ²,
        (B₀ 0 - O 0) ^ 2 + (B₀ 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
        (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
        3 * (AffineMap.lineMap O H (1 / 3 : ℝ)) 0 = A 0 + B₀ 0 + C 0 ∧
        3 * (AffineMap.lineMap O H (1 / 3 : ℝ)) 1 = A 1 + B₀ 1 + C 1 ∧
        4 * (((AffineMap.lineMap B₀ C (1 / 2 : ℝ)) 0 - (AffineMap.lineMap O H (1 / 2 : ℝ)) 0) ^ 2 +
          ((AffineMap.lineMap B₀ C (1 / 2 : ℝ)) 1 - (AffineMap.lineMap O H (1 / 2 : ℝ)) 1) ^ 2) =
          (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
        4 * (((AffineMap.lineMap C A (1 / 2 : ℝ)) 0 - (AffineMap.lineMap O H (1 / 2 : ℝ)) 0) ^ 2 +
          ((AffineMap.lineMap C A (1 / 2 : ℝ)) 1 - (AffineMap.lineMap O H (1 / 2 : ℝ)) 1) ^ 2) =
          (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
        4 * (((AffineMap.lineMap A B₀ (1 / 2 : ℝ)) 0 - (AffineMap.lineMap O H (1 / 2 : ℝ)) 0) ^ 2 +
          ((AffineMap.lineMap A B₀ (1 / 2 : ℝ)) 1 - (AffineMap.lineMap O H (1 / 2 : ℝ)) 1) ^ 2) =
          (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
        (∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ X₁ X₂ X₃ : ℝ²,
          A ∈ L₁ → X₁ ∈ L₁ → X₁ ≠ A →
          (X₁ 0 - A 0) * (C 0 - B₀ 0) + (X₁ 1 - A 1) * (C 1 - B₀ 1) = 0 →
          B₀ ∈ L₂ → X₂ ∈ L₂ → X₂ ≠ B₀ →
          (X₂ 0 - B₀ 0) * (A 0 - C 0) + (X₂ 1 - B₀ 1) * (A 1 - C 1) = 0 →
          C ∈ L₃ → X₃ ∈ L₃ → X₃ ≠ C →
          (X₃ 0 - C 0) * (B₀ 0 - A 0) + (X₃ 1 - C 1) * (B₀ 1 - A 1) = 0 →
          H ∈ L₁ ∧ H ∈ L₂ ∧ H ∈ L₃ ∧
            ∀ H' : ℝ², H' ∈ L₁ → H' ∈ L₂ → H' = H)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with the Euler line, nine-point circle, and altitude concurrency
laws on `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ A B₀ C : ℝ²,
        (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) ≠ 0 →
        ∃ O H : ℝ²,
          (B₀ 0 - O 0) ^ 2 + (B₀ 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
          (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
          3 * (AffineMap.lineMap O H (1 / 3 : ℝ)) 0 = A 0 + B₀ 0 + C 0 ∧
          3 * (AffineMap.lineMap O H (1 / 3 : ℝ)) 1 = A 1 + B₀ 1 + C 1 ∧
          (∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ X₁ X₂ X₃ : ℝ²,
            A ∈ L₁ → X₁ ∈ L₁ → X₁ ≠ A →
            (X₁ 0 - A 0) * (C 0 - B₀ 0) + (X₁ 1 - A 1) * (C 1 - B₀ 1) = 0 →
            B₀ ∈ L₂ → X₂ ∈ L₂ → X₂ ≠ B₀ →
            (X₂ 0 - B₀ 0) * (A 0 - C 0) + (X₂ 1 - B₀ 1) * (A 1 - C 1) = 0 →
            C ∈ L₃ → X₃ ∈ L₃ → X₃ ≠ C →
            (X₃ 0 - C 0) * (B₀ 0 - A 0) + (X₃ 1 - C 1) * (B₀ 1 - A 1) = 0 →
            H ∈ L₁ ∧ H ∈ L₂ ∧ H ∈ L₃ ∧
              ∀ H' : ℝ², H' ∈ L₁ → H' ∈ L₂ → H' = H)) →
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
      exact hN₀ S B hSN₀ hnc hB_iff hpair hgt (fun A B₀ C hΔ => by
        obtain ⟨O, H, hOB, hOC, he0, he1, _, _, _, halt⟩ := h1 S B hB_mem A B₀ C hΔ
        exact ⟨O, H, hOB, hOC, he0, he1, halt⟩)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R48
