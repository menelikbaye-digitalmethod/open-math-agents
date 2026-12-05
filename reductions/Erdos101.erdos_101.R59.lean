import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R59 of Erdős Problem 101

/-!
# Thales Diameter-Circle Law and Hamilton Orthocentric Six-Midpoint Circle (`R59`)

We reduce Erdős Problem 101 via **Thales's inscribed right-angle diameter law** and **Hamilton's
1866 orthocentric quadruple theorem** (equal opposite squared-edge sums and common six-midpoint
nine-point circle centered at `N = (A + B₀ + C + H) / 4`):

1. **Thales Diameter-Circle Law & Hamilton Six-Midpoint Orthocentric Circle (`H1`)**:
   - **(Thales Diameter-Circle Identity)**: for all `A, B₀, X ∈ ℝ²` with midpoint
     `M = lineMap A B₀ (1 / 2 : ℝ)`,
     `4 * ((X - A) · (X - B₀)) = 4 * ‖X - M‖² - ‖B₀ - A‖²`;
   - **(Hamilton Orthocentric Quadruple Law)**: for every `S`, `B` and six-line orthocentric
     configuration `L₁, L₂, L₃, M₁, M₂, M₃ ∈ B` (`B₀, C ∈ L₁`, `C, A ∈ L₂`, `A, B₀ ∈ L₃`,
     `A, H ∈ M₁`, `B₀, H ∈ M₂`, `C, H ∈ M₃`) where `(H - A) ⊥ (C - B₀)` and `(H - B₀) ⊥ (A - C)`:
     1) `(H - C) ⊥ (B₀ - A)` automatically;
     2) opposite edge-square sums are equal:
        `‖A - B₀‖² + ‖C - H‖² = ‖B₀ - C‖² + ‖A - H‖² = ‖C - A‖² + ‖B₀ - H‖²`;
     3) all six edge midpoints lie on a single circle centered at
        `N = lineMap (lineMap A B₀ (1 / 2 : ℝ)) (lineMap C H (1 / 2 : ℝ)) (1 / 2 : ℝ) ∈ ℝ²`.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Hamilton Orthocentric Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles `1 / 12 ≤ ε`, reducing `0 < ε < 1 / 12` to five-free sets
   governed by Hamilton's orthocentric six-midpoint circle law on `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R59

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Thales diameter-circle identity, Hamilton's orthocentric opposite-edge squared-sum law, and
concyclicity of all six edge midpoints around `N = (A + B₀ + C + H) / 4`. -/
def H1 : Prop :=
  (∀ A B₀ X : ℝ²,
    let M := AffineMap.lineMap A B₀ (1 / 2 : ℝ)
    4 * ((X 0 - A 0) * (X 0 - B₀ 0) + (X 1 - A 1) * (X 1 - B₀ 1)) =
      4 * ((X 0 - M 0) ^ 2 + (X 1 - M 1) ^ 2) - ((B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2)) ∧
  (∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ M₁ ∈ B, ∀ M₂ ∈ B, ∀ M₃ ∈ B, ∀ A B₀ C H : ℝ²,
      B₀ ∈ L₁ → C ∈ L₁ → C ∈ L₂ → A ∈ L₂ → A ∈ L₃ → B₀ ∈ L₃ →
      A ∈ M₁ → H ∈ M₁ → B₀ ∈ M₂ → H ∈ M₂ → C ∈ M₃ → H ∈ M₃ →
      (H 0 - A 0) * (C 0 - B₀ 0) + (H 1 - A 1) * (C 1 - B₀ 1) = 0 →
      (H 0 - B₀ 0) * (A 0 - C 0) + (H 1 - B₀ 1) * (A 1 - C 1) = 0 →
      let N := AffineMap.lineMap (AffineMap.lineMap A B₀ (1 / 2 : ℝ))
        (AffineMap.lineMap C H (1 / 2 : ℝ)) (1 / 2 : ℝ)
      let m₁ := AffineMap.lineMap B₀ C (1 / 2 : ℝ)
      let m₂ := AffineMap.lineMap C A (1 / 2 : ℝ)
      let m₃ := AffineMap.lineMap A B₀ (1 / 2 : ℝ)
      let n₁ := AffineMap.lineMap A H (1 / 2 : ℝ)
      let n₂ := AffineMap.lineMap B₀ H (1 / 2 : ℝ)
      let n₃ := AffineMap.lineMap C H (1 / 2 : ℝ)
      m₁ ∈ L₁ ∧ m₂ ∈ L₂ ∧ m₃ ∈ L₃ ∧ n₁ ∈ M₁ ∧ n₂ ∈ M₂ ∧ n₃ ∈ M₃ ∧
      (H 0 - C 0) * (B₀ 0 - A 0) + (H 1 - C 1) * (B₀ 1 - A 1) = 0 ∧
      ((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - H 0) ^ 2 + (C 1 - H 1) ^ 2) =
        ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((A 0 - H 0) ^ 2 + (A 1 - H 1) ^ 2) ∧
      ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((A 0 - H 0) ^ 2 + (A 1 - H 1) ^ 2) =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) + ((B₀ 0 - H 0) ^ 2 + (B₀ 1 - H 1) ^ 2) ∧
      (m₁ 0 - N 0) ^ 2 + (m₁ 1 - N 1) ^ 2 = (m₃ 0 - N 0) ^ 2 + (m₃ 1 - N 1) ^ 2 ∧
      (m₂ 0 - N 0) ^ 2 + (m₂ 1 - N 1) ^ 2 = (m₃ 0 - N 0) ^ 2 + (m₃ 1 - N 1) ^ 2 ∧
      (n₁ 0 - N 0) ^ 2 + (n₁ 1 - N 1) ^ 2 = (m₃ 0 - N 0) ^ 2 + (m₃ 1 - N 1) ^ 2 ∧
      (n₂ 0 - N 0) ^ 2 + (n₂ 1 - N 1) ^ 2 = (m₃ 0 - N 0) ^ 2 + (m₃ 1 - N 1) ^ 2 ∧
      (n₃ 0 - N 0) ^ 2 + (n₃ 1 - N 1) ^ 2 = (m₃ 0 - N 0) ^ 2 + (m₃ 1 - N 1) ^ 2)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with Hamilton's orthocentric six-midpoint circle law on `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N₀ : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N₀ ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ M₁ ∈ B, ∀ M₂ ∈ B, ∀ M₃ ∈ B, ∀ A B₀ C H : ℝ²,
        B₀ ∈ L₁ → C ∈ L₁ → C ∈ L₂ → A ∈ L₂ → A ∈ L₃ → B₀ ∈ L₃ →
        A ∈ M₁ → H ∈ M₁ → B₀ ∈ M₂ → H ∈ M₂ → C ∈ M₃ → H ∈ M₃ →
        (H 0 - A 0) * (C 0 - B₀ 0) + (H 1 - A 1) * (C 1 - B₀ 1) = 0 →
        (H 0 - B₀ 0) * (A 0 - C 0) + (H 1 - B₀ 1) * (A 1 - C 1) = 0 →
        (H 0 - C 0) * (B₀ 0 - A 0) + (H 1 - C 1) * (B₀ 1 - A 1) = 0 ∧
        ((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - H 0) ^ 2 + (C 1 - H 1) ^ 2) =
          ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((A 0 - H 0) ^ 2 + (A 1 - H 1) ^ 2)) →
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
  rintro ⟨_, h1_ham⟩ h2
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
      exact hN₀ S B hSN₀ hnc hB_iff hpair hgt (fun L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃
          A B₀ C H hB1 hC1 hC2 hA2 hA3 hB3 hAM1 hHM1 hBM2 hHM2 hCM3 hHM3 hp1 hp2 => by
        have h := h1_ham S B hB_mem L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃
          A B₀ C H hB1 hC1 hC2 hA2 hA3 hB3 hAM1 hHM1 hBM2 hHM2 hCM3 hHM3 hp1 hp2
        exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R59
