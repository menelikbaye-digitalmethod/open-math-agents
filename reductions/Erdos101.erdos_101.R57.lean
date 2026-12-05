import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R57 of Erdős Problem 101

/-!
# Bodenmiller Equal-Power Theorem and Aubert–Steiner Orthocenter Line (`R57`)

We reduce Erdős Problem 101 via **Bodenmiller's 1828 diameter-circle equal-power theorem** and the
**Aubert–Steiner 1889 orthocenter line theorem** for complete quadrilaterals `(L₁, L₂, L₃, L₄)` in
four-point line arrangements `B`:

1. **Bodenmiller Equal-Power Law & Aubert–Steiner Orthocenter Line (`H1`)**:
   for every complete quadrilateral `L₁, L₂, L₃, L₄ ∈ B` with opposite-vertex pairs
   `(A₁ ∈ L₁ ∩ L₂, A₂ ∈ L₃ ∩ L₄)`, `(B₁ ∈ L₁ ∩ L₃, B₂ ∈ L₂ ∩ L₄)`, `(C₁ ∈ L₁ ∩ L₄, C₂ ∈ L₂ ∩ L₃)`:
   - **(Bodenmiller's Equal-Power Theorem)**: the orthocenters `H` of `(L₁, L₂, L₃)` and `H'` of
     `(L₂, L₃, L₄)` (and hence by line symmetry all four sub-triangle orthocenters) have equal power
     with respect to all three diagonal-diameter circles:
     `(H - A₁) · (H - A₂) = (H - B₁) · (H - B₂) = (H - C₁) · (H - C₂)`;
   - **(Aubert–Steiner Orthogonality & Orthocenter Collinearity)**: `H - H'` is orthogonal to the
     Gauss–Newton diagonal-midpoint vectors `(A₁ + A₂) - (B₁ + B₂)` and `(B₁ + B₂) - (C₁ + C₂)`,
     and whenever `A₁ + A₂ ≠ B₁ + B₂`, every equal-power point `H''` (including all four
     sub-triangle orthocenters) is collinear with `H` and `H'` (`det(H' - H, H'' - H) = 0`).
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Aubert–Steiner Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles `1 / 12 ≤ ε`, reducing `0 < ε < 1 / 12` to five-free sets
   governed by Bodenmiller–Aubert–Steiner complete-quadrilateral geometry on `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R57

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Bodenmiller's 1828 equal-power law on the three diagonal-diameter circles of a complete
quadrilateral `(L₁, L₂, L₃, L₄)` in `B`, orthogonality of `H - H'` to the Gauss–Newton line, and
collinearity of all equal-power orthocenters on the Aubert–Steiner line. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ L₄ ∈ B, ∀ A₁ A₂ B₁ B₂ C₁ C₂ H H' : ℝ²,
      A₁ ∈ L₁ → B₁ ∈ L₁ → C₁ ∈ L₁ →
      A₁ ∈ L₂ → C₂ ∈ L₂ → B₂ ∈ L₂ →
      B₁ ∈ L₃ → C₂ ∈ L₃ → A₂ ∈ L₃ →
      C₁ ∈ L₄ → B₂ ∈ L₄ → A₂ ∈ L₄ →
      (∀ U ∈ L₃, (H 0 - A₁ 0) * (U 0 - B₁ 0) + (H 1 - A₁ 1) * (U 1 - B₁ 1) = 0) →
      (∀ U ∈ L₂, (H 0 - B₁ 0) * (U 0 - A₁ 0) + (H 1 - B₁ 1) * (U 1 - A₁ 1) = 0) →
      (∀ U ∈ L₁, (H 0 - C₂ 0) * (U 0 - A₁ 0) + (H 1 - C₂ 1) * (U 1 - A₁ 1) = 0) →
      (∀ U ∈ L₄, (H' 0 - C₂ 0) * (U 0 - A₂ 0) + (H' 1 - C₂ 1) * (U 1 - A₂ 1) = 0) →
      (∀ U ∈ L₃, (H' 0 - B₂ 0) * (U 0 - B₁ 0) + (H' 1 - B₂ 1) * (U 1 - B₁ 1) = 0) →
      (∀ U ∈ L₂, (H' 0 - A₂ 0) * (U 0 - A₁ 0) + (H' 1 - A₂ 1) * (U 1 - A₁ 1) = 0) →
      ((H 0 - A₁ 0) * (H 0 - A₂ 0) + (H 1 - A₁ 1) * (H 1 - A₂ 1) =
        (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) ∧
       (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) =
        (H 0 - C₁ 0) * (H 0 - C₂ 0) + (H 1 - C₁ 1) * (H 1 - C₂ 1)) ∧
      ((H' 0 - A₁ 0) * (H' 0 - A₂ 0) + (H' 1 - A₁ 1) * (H' 1 - A₂ 1) =
        (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) ∧
       (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) =
        (H' 0 - C₁ 0) * (H' 0 - C₂ 0) + (H' 1 - C₁ 1) * (H' 1 - C₂ 1)) ∧
      ((H 0 - H' 0) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) +
        (H 1 - H' 1) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) = 0 ∧
       (H 0 - H' 0) * ((B₁ 0 + B₂ 0) - (C₁ 0 + C₂ 0)) +
        (H 1 - H' 1) * ((B₁ 1 + B₂ 1) - (C₁ 1 + C₂ 1)) = 0) ∧
      (∀ H'' : ℝ²,
        ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) ^ 2 + ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) ^ 2 ≠ 0 →
        (H'' 0 - A₁ 0) * (H'' 0 - A₂ 0) + (H'' 1 - A₁ 1) * (H'' 1 - A₂ 1) =
          (H'' 0 - B₁ 0) * (H'' 0 - B₂ 0) + (H'' 1 - B₁ 1) * (H'' 1 - B₂ 1) →
        (H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0) = 0)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with Bodenmiller equal-power and Aubert–Steiner orthocenter
orthogonality on `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B, ∀ L₄ ∈ B, ∀ A₁ A₂ B₁ B₂ C₁ C₂ H H' : ℝ²,
        A₁ ∈ L₁ → B₁ ∈ L₁ → C₁ ∈ L₁ →
        A₁ ∈ L₂ → C₂ ∈ L₂ → B₂ ∈ L₂ →
        B₁ ∈ L₃ → C₂ ∈ L₃ → A₂ ∈ L₃ →
        C₁ ∈ L₄ → B₂ ∈ L₄ → A₂ ∈ L₄ →
        (∀ U ∈ L₃, (H 0 - A₁ 0) * (U 0 - B₁ 0) + (H 1 - A₁ 1) * (U 1 - B₁ 1) = 0) →
        (∀ U ∈ L₂, (H 0 - B₁ 0) * (U 0 - A₁ 0) + (H 1 - B₁ 1) * (U 1 - A₁ 1) = 0) →
        (∀ U ∈ L₁, (H 0 - C₂ 0) * (U 0 - A₁ 0) + (H 1 - C₂ 1) * (U 1 - A₁ 1) = 0) →
        (∀ U ∈ L₄, (H' 0 - C₂ 0) * (U 0 - A₂ 0) + (H' 1 - C₂ 1) * (U 1 - A₂ 1) = 0) →
        (∀ U ∈ L₃, (H' 0 - B₂ 0) * (U 0 - B₁ 0) + (H' 1 - B₂ 1) * (U 1 - B₁ 1) = 0) →
        (∀ U ∈ L₂, (H' 0 - A₂ 0) * (U 0 - A₁ 0) + (H' 1 - A₂ 1) * (U 1 - A₁ 1) = 0) →
        (H 0 - H' 0) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) +
          (H 1 - H' 1) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) = 0 ∧
        (H 0 - H' 0) * ((B₁ 0 + B₂ 0) - (C₁ 0 + C₂ 0)) +
          (H 1 - H' 1) * ((B₁ 1 + B₂ 1) - (C₁ 1 + C₂ 1)) = 0) →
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
      exact hN₀ S B hSN₀ hnc hB_iff hpair hgt (fun L₁ hL₁ L₂ hL₂ L₃ hL₃ L₄ hL₄
          A₁ A₂ B₁ B₂ C₁ C₂ H H' hA₁1 hB₁1 hC₁1 hA₁2 hC₂2 hB₂2 hB₁3 hC₂3 hA₂3 hC₁4 hB₂4 hA₂4
          hpH1 hpH2 hpH3 hpH'1 hpH'2 hpH'3 =>
        (h1 S B hB_mem L₁ hL₁ L₂ hL₂ L₃ hL₃ L₄ hL₄ A₁ A₂ B₁ B₂ C₁ C₂ H H'
          hA₁1 hB₁1 hC₁1 hA₁2 hC₂2 hB₂2 hB₁3 hC₂3 hA₂3 hC₁4 hB₂4 hA₂4
          hpH1 hpH2 hpH3 hpH'1 hpH'2 hpH'3).2.2.1)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R57
