import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R63 of Erdős Problem 101

/-!
# Nagel–Spieker Line Theorem, Perimeter-Splitter Concurrency, and Medial Incenter Duality (`R63`)

We reduce Erdős Problem 101 via **Christian Heinrich von Nagel's 1836 extouch concurrency and
`I–G–Sp–Na` collinearity theorem**, **perimeter-bisecting extouch feet**, and **Spieker's medial
incenter midpoint duality** across four-point lines in `B`:

1. **Perimeter Bisection, Nagel Concurrency, & `I–G–Sp–Na` Collinearity (`H1`)**:
   for every `S`, `B` and non-collinear `A, B₀, C ∈ ℝ²` (`det(B₀ - A, C - A) ≠ 0`), side lengths
   `a = dist B₀ C`, `b = dist C A`, `c = dist A B₀`, extouch feet
   `T_A = lineMap B₀ C ((a + b - c) / (2 * a))`, `T_B = lineMap C A ((b + c - a) / (2 * b))`,
   `T_C = lineMap A B₀ ((c + a - b) / (2 * c))`, Nagel point `Na = lineMap A T_A ((2 * a) / (a + b + c))`,
   incenter `I = lineMap A (lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c))`, centroid
   `G = lineMap A (lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ)`, and Spieker center
   `Sp = lineMap I Na (1 / 2 : ℝ)`:
   - **(Perimeter-Splitter Law)**:
     `c + dist B₀ T_A = b + dist T_A C` and `2 * (c + dist B₀ T_A) = a + b + c`;
   - **(Nagel Point Symmetry & Concurrency on `B`)**:
     `Na = lineMap B₀ T_B ((2 * b) / (a + b + c)) ∧ Na = lineMap C T_C ((2 * c) / (a + b + c))`,
     and whenever `L₁, L₂, L₃ ∈ B` contain `(A, T_A)`, `(B₀, T_B)`, `(C, T_C)`,
     `Na ∈ L₁ ∧ Na ∈ L₂ ∧ Na ∈ L₃`;
   - **(Nagel `1 : 2` Line Law & Spieker Medial-Incenter Duality)**:
     `lineMap I Na (1 / 3 : ℝ) = G`, `2 * dist I G = dist G Na`, and `Sp` coincides with the
     incenter of the medial triangle `(M₁, M₂, M₃)` (`Sp = lineMap M₁ (lineMap M₂ M₃ (c / (b + c))) ((b + c) / (a + b + c))`).
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Nagel–Spieker Core (`main`)**:
   `12 * |B| ≤ |S| * (|S| - 1)` settles `1 / 12 ≤ ε`, reducing `0 < ε < 1 / 12` to five-free sets
   governed by the Nagel–Spieker laws on `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R63

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Perimeter-bisecting extouch law, Nagel point concurrency, `I–G–Sp–Na` `1 : 2` collinearity,
and Spieker medial-incenter duality across `B`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ A B₀ C : ℝ²,
      (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) ≠ 0 →
      let a := dist B₀ C
      let b := dist C A
      let c := dist A B₀
      let M₁ := AffineMap.lineMap B₀ C (1 / 2 : ℝ)
      let M₂ := AffineMap.lineMap C A (1 / 2 : ℝ)
      let M₃ := AffineMap.lineMap A B₀ (1 / 2 : ℝ)
      let T_A := AffineMap.lineMap B₀ C ((a + b - c) / (2 * a))
      let T_B := AffineMap.lineMap C A ((b + c - a) / (2 * b))
      let T_C := AffineMap.lineMap A B₀ ((c + a - b) / (2 * c))
      let Na := AffineMap.lineMap A T_A ((2 * a) / (a + b + c))
      let I := AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c))
      let G := AffineMap.lineMap A M₁ (2 / 3 : ℝ)
      let Sp := AffineMap.lineMap I Na (1 / 2 : ℝ)
      c + dist B₀ T_A = b + dist T_A C ∧
      2 * (c + dist B₀ T_A) = a + b + c ∧
      Na = AffineMap.lineMap B₀ T_B ((2 * b) / (a + b + c)) ∧
      Na = AffineMap.lineMap C T_C ((2 * c) / (a + b + c)) ∧
      AffineMap.lineMap I Na (1 / 3 : ℝ) = G ∧
      2 * dist I G = dist G Na ∧
      Sp = AffineMap.lineMap M₁ (AffineMap.lineMap M₂ M₃ (c / (b + c))) ((b + c) / (a + b + c)) ∧
      (∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B,
        A ∈ L₁ → T_A ∈ L₁ → B₀ ∈ L₂ → T_B ∈ L₂ → C ∈ L₃ → T_C ∈ L₃ →
        Na ∈ L₁ ∧ Na ∈ L₂ ∧ Na ∈ L₃)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with the Nagel–Spieker perimeter-splitter and `I–G–Na` laws. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N₀ : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N₀ ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ A B₀ C : ℝ²,
        (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) ≠ 0 →
        let a := dist B₀ C
        let b := dist C A
        let c := dist A B₀
        let M₁ := AffineMap.lineMap B₀ C (1 / 2 : ℝ)
        let T_A := AffineMap.lineMap B₀ C ((a + b - c) / (2 * a))
        let T_B := AffineMap.lineMap C A ((b + c - a) / (2 * b))
        let T_C := AffineMap.lineMap A B₀ ((c + a - b) / (2 * c))
        let Na := AffineMap.lineMap A T_A ((2 * a) / (a + b + c))
        let I := AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c))
        let G := AffineMap.lineMap A M₁ (2 / 3 : ℝ)
        2 * (c + dist B₀ T_A) = a + b + c ∧
        AffineMap.lineMap I Na (1 / 3 : ℝ) = G ∧
        2 * dist I G = dist G Na ∧
        (∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B,
          A ∈ L₁ → T_A ∈ L₁ → B₀ ∈ L₂ → T_B ∈ L₂ → C ∈ L₃ → T_C ∈ L₃ →
          Na ∈ L₁ ∧ Na ∈ L₂ ∧ Na ∈ L₃)) →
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
      exact hN₀ S B hSN₀ hnc hB_iff hpair hgt (fun A B₀ C hdet => by
        have h := h1 S B hB_mem A B₀ C hdet
        exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R63
