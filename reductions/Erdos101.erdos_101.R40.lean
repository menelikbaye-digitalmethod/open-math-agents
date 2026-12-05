import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R40 of Erdős Problem 101

/-!
# Projective Line-Covector Duality, Parallel Disjointness, and Cramer–Cayley `3×3` Concurrency (`R40`)

We reduce Erdős Problem 101 by passing to the **dual line-covector space** `(aL L, bL L, cL L) ∈ ℝ³`
representing every four-point line `L ∈ B` as an exact algebraic hyperplane `aL L * x + bL L * y + cL L = 0`:

1. **Exact Implicit Covector Duality, Parallel Disjointness, & Cramer `3×3` Concurrency (`H1`)**:
   for every finite planar set `S` and `B` with `∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)`,
   there exist covector maps `aL bL cL : AffineSubspace ℝ ℝ² → ℝ` such that:
   - **(Exact Hyperplane Representation)**: for every `L ∈ B`, `0 < (aL L) ^ 2 + (bL L) ^ 2` and
     `∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0`;
   - **(Parallel Disjointness)**: for all `L₁, L₂ ∈ B` with `L₁ ≠ L₂` and
     `aL L₁ * bL L₂ - aL L₂ * bL L₁ = 0`, `∀ p : ℝ², ¬ (p ∈ L₁ ∧ p ∈ L₂)`;
   - **(Cramer Meet & Cayley `3×3` Concurrency Criterion)**: for all `L₁, L₂ ∈ B` with
     `Δ = aL L₁ * bL L₂ - aL L₂ * bL L₁ ≠ 0`, the unique intersection `p ∈ L₁ ∩ L₂` has coordinates
     `Δ * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁`, `Δ * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁`, and
     every `L₃ ∈ B` satisfies `p ∈ L₃` **if and only if** the `3×3` Cayley determinant vanishes:
     `aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
      bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
      cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) = 0`.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Dual Covector Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles all `1 / 12 ≤ ε` unconditionally, reducing `0 < ε < 1 / 12`
   to the dual covector algebra `(aL, bL, cL)` on `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R40

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Canonical line-covector representation `(aL, bL, cL)`, parallel disjointness, and Cramer–Cayley
`3×3` determinant concurrency criterion across `B`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (aL bL cL : AffineSubspace ℝ ℝ² → ℝ),
      (∀ L ∈ B,
        0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
        ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0) ∧
      (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        L₁ ≠ L₂ → aL L₁ * bL L₂ - aL L₂ * bL L₁ = 0 →
        ∀ p : ℝ², ¬ (p ∈ L₁ ∧ p ∈ L₂)) ∧
      (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        aL L₁ * bL L₂ - aL L₂ * bL L₁ ≠ 0 →
        ∃ p : ℝ², p ∈ L₁ ∧ p ∈ L₂ ∧
          (∀ q : ℝ², q ∈ L₁ → q ∈ L₂ → q = p) ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁ ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁ ∧
          ∀ L₃ ∈ B,
            (p ∈ L₃ ↔
              aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
                bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
                cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) = 0))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with the dual line-covector representation `(aL, bL, cL)` and
the `3×3` Cramer–Cayley concurrency characterization. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (aL bL cL : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ L ∈ B,
        0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
        ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0) →
      (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        L₁ ≠ L₂ → aL L₁ * bL L₂ - aL L₂ * bL L₁ = 0 →
        ∀ p : ℝ², ¬ (p ∈ L₁ ∧ p ∈ L₂)) →
      (∀ L₁ ∈ B, ∀ L₂ ∈ B,
        aL L₁ * bL L₂ - aL L₂ * bL L₁ ≠ 0 →
        ∃ p : ℝ², p ∈ L₁ ∧ p ∈ L₂ ∧
          (∀ q : ℝ², q ∈ L₁ → q ∈ L₂ → q = p) ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁ ∧
          (aL L₁ * bL L₂ - aL L₂ * bL L₁) * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁ ∧
          ∀ L₃ ∈ B,
            (p ∈ L₃ ↔
              aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
                bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
                cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) = 0)) →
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
      obtain ⟨aL, bL, cL, hrep, hpar, hcram⟩ := h1 S B hB_mem
      exact hN₀ S B aL bL cL hSN₀ hnc hB_iff hpair hgt hrep hpar hcram
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R40
