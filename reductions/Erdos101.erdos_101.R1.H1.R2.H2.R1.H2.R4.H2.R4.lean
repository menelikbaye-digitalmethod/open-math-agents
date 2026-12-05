import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2.R4 of step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R4.H2
-- Credit: @usjpin

/-!
# Outer versus inner position of the curve strip

The separation hypothesis of the step places the four marked points of every line of `D` in four
vertical strips. Strip `i` lies entirely to the left of strip `j`, or entirely to the right of it.
The polynomial has to capture points of strip `0`, the set `A`. This reduction splits on where
strip `0` sits among the four strips.

* `H1` (outer strip): strip `0` lies to the left of every other strip, or to the right of every
  other strip. Every line of `D` then leaves its strip-`0` point on one side only.
* `H2` (inner strip): some strip lies to the left of strip `0` and some strip lies to its right.
  Every line of `D` then passes through its strip-`0` point between two of its other marked points.

`main` proves that one of the two cases always holds and combines the constants
(`max` of the degrees and thresholds, `min` of the densities).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R4

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- The step when strip `0` is an outer strip (leftmost or rightmost). -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S A : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
      (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²), N ≤ S.card → A ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → δ * (S.card : ℝ)^2 ≤ D.card →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ D, ∀ i, pt L i ∈ S ∧ pt L i ∈ L) → (∀ L ∈ D, pt L 0 ∈ A) →
      (∀ i j, i ≠ j → (∀ L ∈ D, ∀ M ∈ D, pt L i 0 < pt M j 0) ∨
        (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M i 0)) →
      ((∀ j : Fin 4, j ≠ 0 → ∀ L ∈ D, ∀ M ∈ D, pt L 0 0 < pt M j 0) ∨
        (∀ j : Fin 4, j ≠ 0 → ∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M 0 0)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (A.filter (fun p => eval (fun i => p i) F = 0)).card

/-- The step when strip `0` is an inner strip (another strip on each side of it). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S A : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
      (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²), N ≤ S.card → A ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → δ * (S.card : ℝ)^2 ≤ D.card →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ D, ∀ i, pt L i ∈ S ∧ pt L i ∈ L) → (∀ L ∈ D, pt L 0 ∈ A) →
      (∀ i j, i ≠ j → (∀ L ∈ D, ∀ M ∈ D, pt L i 0 < pt M j 0) ∨
        (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M i 0)) →
      (∃ j k : Fin 4, j ≠ 0 ∧ k ≠ 0 ∧ (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M 0 0) ∧
        (∀ L ∈ D, ∀ M ∈ D, pt L 0 0 < pt M k 0)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (A.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2
  intro δ hδ
  obtain ⟨d1, c1, hc1, N1, k1⟩ := h1 δ hδ
  obtain ⟨d2, c2, hc2, N2, k2⟩ := h2 δ hδ
  refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
  intro S A D pt hN hA h5 hden hD hpt hA0 hord
  by_cases hin : ∃ j k : Fin 4, j ≠ 0 ∧ k ≠ 0 ∧ (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M 0 0) ∧
      (∀ L ∈ D, ∀ M ∈ D, pt L 0 0 < pt M k 0)
  · obtain ⟨F, hF, hdeg, hcard⟩ :=
      k2 S A D pt (le_trans (le_max_right _ _) hN) hA h5 hden hD hpt hA0 hord hin
    exact ⟨F, hF, hdeg.trans (le_max_right _ _),
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) hcard⟩
  · have hout : (∀ j : Fin 4, j ≠ 0 → ∀ L ∈ D, ∀ M ∈ D, pt L 0 0 < pt M j 0) ∨
        (∀ j : Fin 4, j ≠ 0 → ∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M 0 0) := by
      by_cases hl : ∃ j : Fin 4, j ≠ 0 ∧ ∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M 0 0
      · right
        obtain ⟨j, hj, hj0⟩ := hl
        intro k hk
        rcases hord k 0 hk with h | h
        · exact h
        · exact absurd ⟨j, k, hj, hk, hj0, h⟩ hin
      · left
        intro k hk
        rcases hord 0 k (Ne.symm hk) with h | h
        · exact h
        · exact absurd ⟨k, hk, h⟩ hl
    obtain ⟨F, hF, hdeg, hcard⟩ :=
      k1 S A D pt (le_trans (le_max_left _ _) hN) hA h5 hden hD hpt hA0 hord hout
    exact ⟨F, hF, hdeg.trans (le_max_left _ _),
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hcard⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R4
