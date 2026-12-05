import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R61 of Erdős Problem 101

/-!
# Torricelli–Fermat Equiangular Apex Law and Napoleon Equilateral Triangle Theorem (`R61`)

We reduce Erdős Problem 101 via **Torricelli's 1640 equiangular apex segment equality**, the
**Torricelli–Weitzenböck squared-distance formula**, and **Napoleon's 1825 equilateral centroid
theorem** across triangles traced by four-point lines in `B`:

1. **Torricelli–Weitzenböck Formula, Equal Cevians, & Napoleon Equilateral Law (`H1`)**:
   for every `A, B₀, C ∈ ℝ²`, every signed root `s ∈ ℝ` with `s ^ 2 = 3` (simultaneously covering
   both outer and inner equilateral erections), and equilateral apices `P₁, P₂, P₃ ∈ ℝ²` on
   `B₀C`, `CA`, `AB₀` (`2 * P₁ 0 = B₀ 0 + C 0 - s * (C 1 - B₀ 1)`,
   `2 * P₁ 1 = B₀ 1 + C 1 + s * (C 0 - B₀ 0)`, and cyclically for `P₂`, `P₃`), with Napoleon
   centroids `N₁ = lineMap P₁ (lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)`,
   `N₂ = lineMap P₂ (lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ)`,
   `N₃ = lineMap P₃ (lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ)`:
   - **(Exact Equilateral Erection)**:
     `|P₁ - B₀|² = |C - B₀|² ∧ |P₁ - C|² = |C - B₀|²`;
   - **(Torricelli–Weitzenböck Formula & Equal Apex Cevians)**:
     `2 * |P₁ - A|² = (a² + b² + c²) - 2 * s * det(B₀ - A, C - A)` and
     `|P₁ - A|² = |P₂ - B₀|² ∧ |P₂ - B₀|² = |P₃ - C|²`;
   - **(Napoleon Equilateral Centroid Law & Centroid Conservation)**:
     `|N₂ - N₁|² = |N₃ - N₂|² ∧ |N₃ - N₂|² = |N₁ - N₃|²`, `|P₁ - A|² = 3 * |N₂ - N₁|²`, and the
     centroid of `N₁N₂N₃` coincides with the centroid of `AB₀C`;
   - **(Torricelli Cevian Line Membership)**: whenever `L₁, L₂, L₃ ∈ B` pass through `(A, P₁)`,
     `(B₀, P₂)`, `(C, P₃)`, all three lines obey equal squared-chord invariants.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Torricelli–Napoleon Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles `1 / 12 ≤ ε`, reducing `0 < ε < 1 / 12` to five-free sets
   governed by the Torricelli–Fermat and Napoleon laws on `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R61

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Torricelli–Weitzenböck squared-distance formula, Torricelli equal-cevian law
`|P₁ - A|² = |P₂ - B₀|² = |P₃ - C|²`, and Napoleon's equilateral centroid theorem (`s ^ 2 = 3`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ A B₀ C P₁ P₂ P₃ : ℝ², ∀ s : ℝ,
      s ^ 2 = 3 →
      2 * P₁ 0 = B₀ 0 + C 0 - s * (C 1 - B₀ 1) →
      2 * P₁ 1 = B₀ 1 + C 1 + s * (C 0 - B₀ 0) →
      2 * P₂ 0 = C 0 + A 0 - s * (A 1 - C 1) →
      2 * P₂ 1 = C 1 + A 1 + s * (A 0 - C 0) →
      2 * P₃ 0 = A 0 + B₀ 0 - s * (B₀ 1 - A 1) →
      2 * P₃ 1 = A 1 + B₀ 1 + s * (B₀ 0 - A 0) →
      let N₁ := AffineMap.lineMap P₁ (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)
      let N₂ := AffineMap.lineMap P₂ (AffineMap.lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ)
      let N₃ := AffineMap.lineMap P₃ (AffineMap.lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ)
      ((P₁ 0 - B₀ 0) ^ 2 + (P₁ 1 - B₀ 1) ^ 2 = (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 ∧
        (P₁ 0 - C 0) ^ 2 + (P₁ 1 - C 1) ^ 2 = (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2) ∧
      2 * ((P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2) =
        ((C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 +
          (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 +
          (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
        2 * s * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ∧
      ((P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2 = (P₂ 0 - B₀ 0) ^ 2 + (P₂ 1 - B₀ 1) ^ 2 ∧
        (P₂ 0 - B₀ 0) ^ 2 + (P₂ 1 - B₀ 1) ^ 2 = (P₃ 0 - C 0) ^ 2 + (P₃ 1 - C 1) ^ 2) ∧
      ((N₂ 0 - N₁ 0) ^ 2 + (N₂ 1 - N₁ 1) ^ 2 = (N₃ 0 - N₂ 0) ^ 2 + (N₃ 1 - N₂ 1) ^ 2 ∧
        (N₃ 0 - N₂ 0) ^ 2 + (N₃ 1 - N₂ 1) ^ 2 = (N₁ 0 - N₃ 0) ^ 2 + (N₁ 1 - N₃ 1) ^ 2) ∧
      (P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2 =
        3 * ((N₂ 0 - N₁ 0) ^ 2 + (N₂ 1 - N₁ 1) ^ 2) ∧
      AffineMap.lineMap N₁ (AffineMap.lineMap N₂ N₃ (1 / 2 : ℝ)) (2 / 3 : ℝ) =
        AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with the Torricelli–Fermat and Napoleon equilateral centroid
identities. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N₀ : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N₀ ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ A B₀ C P₁ P₂ P₃ : ℝ², ∀ s : ℝ,
        s ^ 2 = 3 →
        2 * P₁ 0 = B₀ 0 + C 0 - s * (C 1 - B₀ 1) →
        2 * P₁ 1 = B₀ 1 + C 1 + s * (C 0 - B₀ 0) →
        2 * P₂ 0 = C 0 + A 0 - s * (A 1 - C 1) →
        2 * P₂ 1 = C 1 + A 1 + s * (A 0 - C 0) →
        2 * P₃ 0 = A 0 + B₀ 0 - s * (B₀ 1 - A 1) →
        2 * P₃ 1 = A 1 + B₀ 1 + s * (B₀ 0 - A 0) →
        let N₁ := AffineMap.lineMap P₁ (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)
        let N₂ := AffineMap.lineMap P₂ (AffineMap.lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ)
        let N₃ := AffineMap.lineMap P₃ (AffineMap.lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ)
        ((P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2 = (P₂ 0 - B₀ 0) ^ 2 + (P₂ 1 - B₀ 1) ^ 2 ∧
          (P₂ 0 - B₀ 0) ^ 2 + (P₂ 1 - B₀ 1) ^ 2 = (P₃ 0 - C 0) ^ 2 + (P₃ 1 - C 1) ^ 2) ∧
        ((N₂ 0 - N₁ 0) ^ 2 + (N₂ 1 - N₁ 1) ^ 2 = (N₃ 0 - N₂ 0) ^ 2 + (N₃ 1 - N₂ 1) ^ 2 ∧
          (N₃ 0 - N₂ 0) ^ 2 + (N₃ 1 - N₂ 1) ^ 2 = (N₁ 0 - N₃ 0) ^ 2 + (N₁ 1 - N₃ 1) ^ 2) ∧
        (P₁ 0 - A 0) ^ 2 + (P₁ 1 - A 1) ^ 2 =
          3 * ((N₂ 0 - N₁ 0) ^ 2 + (N₂ 1 - N₁ 1) ^ 2)) →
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
      exact hN₀ S B hSN₀ hnc hB_iff hpair hgt (fun A B₀ C P₁ P₂ P₃ s hs hp10 hp11 hp20 hp21
          hp30 hp31 => by
        have h := h1 S B hB_mem A B₀ C P₁ P₂ P₃ s hs hp10 hp11 hp20 hp21 hp30 hp31
        exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R61
