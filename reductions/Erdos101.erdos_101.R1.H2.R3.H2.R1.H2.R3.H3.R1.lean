import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# Melchior plus pair counting settles every `ε ≥ 1/14` for `Erdos101.R1.H2.R3.H2.R1.H2.R3.H3`

The parent step asks, for every `ε > 0`, that a family `A` of four-point lines of a point set
`S` on a curve `F = 0` (as described there) satisfies `|A| ≤ ε n^2`.

- `H1` (proved in a companion pull request): for a finite planar set `T` with at least five
  points and no five collinear, every family `A` of four-point lines of `T` satisfies
  `14 * |A| ≤ |T| * (|T| - 1)`. Proof: an ordered pair of distinct points spans exactly one
  line, so counting ordered pairs gives `2 t2 + 12 t4 ≤ |T| (|T| - 1)`, where `tk` is the number
  of lines with exactly `k` points; Melchior's inequality gives `t4 ≤ t2`, and `|A| ≤ t4`.
- `H2`: the parent statement restricted to `ε < 1/14`.

`main` treats `ε ≥ 1/14` with `H1` (taking `N = 16`; a set with at most four points spans at
most `16` lines, which covers the sets too small for `H1`) and passes `ε < 1/14` to `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open Finset
open scoped BigOperators

/-- Melchior-strengthened pair-counting bound: with at least five points and no five collinear,
any family of four-point lines has at most `|T| (|T| - 1) / 14` members. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    14 * A.card ≤ T.card * (T.card - 1)

/-- The parent statement (with its two premises) for densities `0 < ε < 1/14`. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 14 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
  ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
  (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2 pH1 pH2 d ε hε
  by_cases hsmall : ε < 1 / 14
  · exact h2 pH1 pH2 d ε hε hsmall
  · have hbig : (1 : ℝ) / 14 ≤ ε := le_of_not_gt hsmall
    refine ⟨16, fun n hn S hSn hnc F _ _ _ _ _ A hA => ?_⟩
    have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hA L hL).1
    have key : 14 * A.card ≤ n * n := by
      by_cases h5 : 5 ≤ S.card
      · have h14 := h1 S A h5 hnc hA4
        have hm : S.card * (S.card - 1) ≤ n * n := Nat.mul_le_mul hSn (by omega)
        omega
      · have hsub : A ⊆ S.offDiag.image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) := by
          intro L hL
          have h := hA4 L hL
          dsimp only [linesWithPointsFor] at h
          obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩ := h
          exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩
        have hAo : A.card ≤ S.offDiag.card := (Finset.card_le_card hsub).trans Finset.card_image_le
        have ho : S.offDiag.card ≤ S.card * S.card := by
          rw [Finset.offDiag_card]
          exact Nat.sub_le _ _
        have h16 : S.card * S.card ≤ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
        have hnn : 16 * 16 ≤ n * n := Nat.mul_le_mul hn hn
        omega
    have keyR : (14 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact_mod_cast key
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    calc (A.card : ℝ) ≤ (1 / 14) * (n : ℝ) ^ 2 := by linarith
      _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hbig hn2

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3_H3_R1
