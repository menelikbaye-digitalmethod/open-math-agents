import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R39 of Erdős Problem 101

/-!
# Chasles Signed-Area Law and Projective Cross-Ratio Invariance on Four-Point Lines (`R39`)

We reduce Erdős Problem 101 via **Chasles's Fundamental Theorem on the Projective Invariance of the
Four-Point Cross-Ratio** and the intrinsic cross-ratio spectrum `χ : B → (1, ∞)` on four-point lines:

1. **Chasles Ray-Area Cross-Ratio Law & Perspectivity Invariance (`H1`)**:
   - **(Projective Cross-Ratio Invariance)**: for any perspectivity center `o ∈ ℝ²` and two lines
     `line[ℝ, u, v]`, `line[ℝ, u', v']` avoiding `o` (`u ≠ v`, `u' ≠ v'`), if `pᵢ = lineMap u v rᵢ`
     and `qᵢ = lineMap u' v' sᵢ` (`i = 0, 1, 2, 3`, `qᵢ ≠ o`) are centrally perspective from `o`
     (`qᵢ ∈ line[ℝ, o, pᵢ]`), then the affine cross-ratio is projectively invariant:
     `((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) =
      ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁))`;
   - **(Canonical Cross-Ratio Spectrum `χ L > 1` & Ray-Area Identity)**: every four-point line
     `L ∈ B` decomposes into ordered points `S ∩ L = {q₀ L, q₁ L, q₂ L, q₃ L}` with an intrinsic
     cross-ratio `1 < χ L` such that from *every* external point `o ∉ L`, the four ray-area
     determinants `det₂(qᵢ L - o, qⱼ L - o)` satisfy the universal `o`-independent ratio law
     `det₂(q₂ L - o, q₀ L - o) * det₂(q₃ L - o, q₁ L - o) =
      χ L * (det₂(q₂ L - o, q₁ L - o) * det₂(q₃ L - o, q₀ L - o))` with nonzero denominator product.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Sub-Steiner Cross-Ratio Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles all `1 / 12 ≤ ε` unconditionally, reducing `0 < ε < 1 / 12`
   to ruling out five-free supersaturated configurations equipped with `χ : B → (1, ∞)` and Chasles
   perspectivity invariance across every pencil center `o ∈ S \ L`.
-/

namespace OMA.R_Erdos101_erdos_101_R39

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Chasles projective invariance of the four-point cross-ratio under central perspectivity and
canonical ordered cross-ratio invariant `1 < χ L` governing all external ray-area products. -/
def H1 : Prop :=
  (∀ (o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ²) (r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ : ℝ),
    u ≠ v → u' ≠ v' →
    o ∉ line[ℝ, u, v] → o ∉ line[ℝ, u', v'] →
    p₀ = AffineMap.lineMap u v r₀ →
    p₁ = AffineMap.lineMap u v r₁ →
    p₂ = AffineMap.lineMap u v r₂ →
    p₃ = AffineMap.lineMap u v r₃ →
    q₀ = AffineMap.lineMap u' v' s₀ →
    q₁ = AffineMap.lineMap u' v' s₁ →
    q₂ = AffineMap.lineMap u' v' s₂ →
    q₃ = AffineMap.lineMap u' v' s₃ →
    q₀ ≠ o → q₁ ≠ o → q₂ ≠ o → q₃ ≠ o →
    q₀ ∈ line[ℝ, o, p₀] → q₁ ∈ line[ℝ, o, p₁] →
    q₂ ∈ line[ℝ, o, p₂] → q₃ ∈ line[ℝ, o, p₃] →
    ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) =
      ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁))) ∧
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²) (χ : AffineSubspace ℝ ℝ² → ℝ),
      ∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        1 < χ L ∧
        ∀ o : ℝ², o ∉ L →
          (((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0)) ≠ 0 ∧
          (((q₂ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₀ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₁ L) 0 - o 0)) =
          χ L * ((((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0)))

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with Chasles projective cross-ratio invariance and the canonical
external ray-area cross-ratio spectrum `1 < χ L` across `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²) (χ : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ (o u v u' v' a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ²) (r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ : ℝ),
        u ≠ v → u' ≠ v' →
        o ∉ line[ℝ, u, v] → o ∉ line[ℝ, u', v'] →
        a₀ = AffineMap.lineMap u v r₀ →
        a₁ = AffineMap.lineMap u v r₁ →
        a₂ = AffineMap.lineMap u v r₂ →
        a₃ = AffineMap.lineMap u v r₃ →
        b₀ = AffineMap.lineMap u' v' s₀ →
        b₁ = AffineMap.lineMap u' v' s₁ →
        b₂ = AffineMap.lineMap u' v' s₂ →
        b₃ = AffineMap.lineMap u' v' s₃ →
        b₀ ≠ o → b₁ ≠ o → b₂ ≠ o → b₃ ≠ o →
        b₀ ∈ line[ℝ, o, a₀] → b₁ ∈ line[ℝ, o, a₁] →
        b₂ ∈ line[ℝ, o, a₂] → b₃ ∈ line[ℝ, o, a₃] →
        ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) =
          ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁))) →
      (∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        1 < χ L ∧
        ∀ o : ℝ², o ∉ L →
          (((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0)) ≠ 0 ∧
          (((q₂ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₀ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₁ L) 0 - o 0)) =
          χ L * ((((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0)))) →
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
  rintro ⟨h1_chasles, h1_B⟩ h2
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
      obtain ⟨q₀, q₁, q₂, q₃, χ, hB_cr⟩ := h1_B S B hB_mem
      exact hN₀ S B q₀ q₁ q₂ q₃ χ hSN₀ hnc hB_iff hpair hgt h1_chasles hB_cr
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R39
