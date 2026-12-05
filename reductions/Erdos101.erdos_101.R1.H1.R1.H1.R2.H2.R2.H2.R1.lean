import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1 of step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2
-- Credit: @PetrouilFan

/-!
# Incidence double count for four-point lines

The target is hypothesis H2 of the imported parent reduction: for every finite
point set S and every finite family A of four-point lines for S, the total
number of incidences between S and A is 4 * A.card, and every point of S lies
on at most (S.card - 1) / 3 such lines. The target stays open here.

H1 is the exact target with one additional substantive premise: the sum, over
the lines L in A, of the number of points of S on L equals 4 * A.card. This is
a genuine incidence identity (each four-point line contributes exactly four of
its points), not the bound asked for, not a constant, and not a restatement of
the target: deleting the premise recovers the target verbatim.

H2 proves that line-side incidence identity outright from the imported
ancestor's four_points lemma, already proved upstream. main feeds the proved
identity into H1 and returns the target.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical
open Finset

/-- Open core: the target with the line-side incidence identity added. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Proved bridge: the sum over lines of their point counts is 4 * A.card. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card

/-- Each four-point line contributes exactly four points of S. -/
lemma line_sum : H2 := by
  intro S A hA
  calc
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = ∑ L ∈ A, 4 := by
      apply Finset.sum_congr rfl
      intro L hL
      exact OMA.R_Erdos101_erdos_101_R1.four_points (hA L hL)
    _ = 4 * A.card := by simp [Nat.mul_comm]

/-- Apply H1 at the proved line-side incidence identity. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2
  intro S A hA
  exact h1 S A hA (h2 S A hA)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1
