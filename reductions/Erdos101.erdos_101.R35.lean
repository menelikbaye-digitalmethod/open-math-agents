import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R35 of Erdős Problem 101

/-!
# Brahmagupta–Paraboloid Lifting and Non-Equidistant Radial-Shell Parameterization (`R35`)

We reduce Erdős Problem 101 via the paraboloid of revolution `z_o(p) = (p₀ - o₀)² + (p₁ - o₁)²`
centered at a generic non-equidistant origin `o ∈ ℝ²` together with Brahmagupta's two-square
decomposition along every four-point line `L ∈ B`:

1. **Generic Non-Equidistant Center & Brahmagupta Secant-Parabola Law (`H1`)**:
   - there exists a center `o ∈ ℝ²` such that `z_o(p) = (p₀ - o₀)² + (p₁ - o₁)²` is strictly
     injective on `S` (`|S.image z_o| = |S|`, no two points of `S` lie on any circle around `o`);
   - every four-point line `L ∈ B` admits normal-tangent parameters `(A L, Bc L, C L)` with
     `0 < A L ^ 2 + Bc L ^ 2` such that `p ∈ L ↔ A L * (p₀ - o₀) + Bc L * (p₁ - o₁) = C L`,
     the tangent coordinate `τ_L(p) = Bc L * (p₀ - o₀) - A L * (p₁ - o₁)` is injective on `L`, and
     every `p ∈ L` satisfies the exact univariate parabola identity
     `(A L ^ 2 + Bc L ^ 2) * z_o(p) = C L ^ 2 + τ_L(p) ^ 2`.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Distinct-Shell Spectrum (`main`)**:
   - `12 * |B| ≤ |S| * (|S| - 1)` settles all `1 / 12 ≤ ε`;
   - every `L ∈ B` meets `4` distinct concentric radial shells (`|((S ∩ L).image z_o)| = 4`) with
     non-opposite tangent coordinates `τ_L(p) + τ_L(q) ≠ 0` for all `p ≠ q ∈ S ∩ L`.
-/

namespace OMA.R_Erdos101_erdos_101_R35

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Generic non-equidistant center `o ∈ ℝ²` (`z_o` strictly injective on `S`) and Brahmagupta
normal-tangent parabola parameterization `(A L, Bc L, C L)` of every four-point line `L ∈ B`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (o : ℝ²) (A Bc C : AffineSubspace ℝ ℝ² → ℝ),
      Set.InjOn (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) (S : Set ℝ²) ∧
      ∀ L ∈ B,
        0 < A L ^ 2 + Bc L ^ 2 ∧
        (∀ p : ℝ², p ∈ L ↔ A L * (p 0 - o 0) + Bc L * (p 1 - o 1) = C L) ∧
        Set.InjOn (fun p : ℝ² => Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) (L : Set ℝ²) ∧
        (∀ p ∈ L,
          (A L ^ 2 + Bc L ^ 2) * ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) =
            C L ^ 2 + (Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) ^ 2)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with a strictly injective radial-shell height `z_o`, exact
Brahmagupta parabola laws `(A² + Bc²) * z_o(p) = C² + τ_L(p)²`, `4`-shell line intersections, and
non-opposite tangent coordinates `τ_L(p) + τ_L(q) ≠ 0` for all `p ≠ q ∈ S ∩ L`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (o : ℝ²) (A Bc C : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Set.InjOn (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) (S : Set ℝ²) →
      (S.image (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)).card = S.card →
      (∀ L ∈ B,
        0 < A L ^ 2 + Bc L ^ 2 ∧
        (∀ p : ℝ², p ∈ L ↔ A L * (p 0 - o 0) + Bc L * (p 1 - o 1) = C L) ∧
        ((S.filter (fun p => p ∈ L)).image
          (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)).card = 4 ∧
        (∀ p ∈ L,
          (A L ^ 2 + Bc L ^ 2) * ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) =
            C L ^ 2 + (Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) ^ 2) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
          (Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) +
            (Bc L * (q 0 - o 0) - A L * (q 1 - o 1)) ≠ 0)) →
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
      obtain ⟨o, A, Bc, C, hinj_z, hBL⟩ := h1 S B hB_mem
      have hcard_imgS :
          (S.image (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)).card = S.card :=
        Finset.card_image_of_injOn hinj_z
      have hBL_ext : ∀ L ∈ B,
          0 < A L ^ 2 + Bc L ^ 2 ∧
          (∀ p : ℝ², p ∈ L ↔ A L * (p 0 - o 0) + Bc L * (p 1 - o 1) = C L) ∧
          ((S.filter (fun p => p ∈ L)).image
            (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)).card = 4 ∧
          (∀ p ∈ L,
            (A L ^ 2 + Bc L ^ 2) * ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) =
              C L ^ 2 + (Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) ^ 2) ∧
          (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
            (Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) +
              (Bc L * (q 0 - o 0) - A L * (q 1 - o 1)) ≠ 0) := by
        intro L hL
        obtain ⟨hD_pos, hiff, _hinj_t, hparab⟩ := hBL L hL
        have hinj_FL : Set.InjOn (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)
            ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) :=
          hinj_z.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
        have hcard4 : ((S.filter (fun p => p ∈ L)).image
            (fun p : ℝ² => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)).card = 4 :=
          (Finset.card_image_of_injOn hinj_FL).trans (four_points (hB_mem L hL))
        refine ⟨hD_pos, hiff, hcard4, hparab, ?_⟩
        intro p hpS q hqS hpL hqL hpq hsum0
        have hp_eq := hparab p hpL
        have hq_eq := hparab q hqL
        have hsq_eq :
            (Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) ^ 2 =
              (Bc L * (q 0 - o 0) - A L * (q 1 - o 1)) ^ 2 := by
          linear_combination ((Bc L * (p 0 - o 0) - A L * (p 1 - o 1)) -
            (Bc L * (q 0 - o 0) - A L * (q 1 - o 1))) * hsum0
        have hdz : (A L ^ 2 + Bc L ^ 2) *
            (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) - ((q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2)) = 0 := by
          rw [hsq_eq] at hp_eq
          linear_combination hp_eq - hq_eq
        have hz_eq : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = (q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdz).resolve_left hD_pos.ne')
        exact hpq (hinj_z hpS hqS hz_eq)
      exact hN₀ S B o A Bc C hSN₀ hnc hB_iff hpair hgt hinj_z hcard_imgS hBL_ext
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R35
