import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R2
import Mathlib

/-!
# Pencil bound for four-point lines as a premise (`R1.H2.R2.H2.R3.H2.R2.H3.R1`)

`H1` is the pencil bound: distinct four-point lines through a point `p` of `S` meet only at `p`,
so each carries three further points of `S` and these triples are disjoint; hence any family `A`
of four-point lines satisfies `3 * #(lines of A through p) ≤ S.card - 1` for every `p ∈ S`.

`H2` is the step with this pencil bound for its family `A` of good lines as an additional
premise. The glue discharges the premise from `H1`, since every good line is a four-point line.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset Polynomial
open scoped BigOperators

/-- Pencil bound: at most `(S.card - 1) / 3` four-point lines of a family pass through a point. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1

/-- The step with the pencil bound for the good-line family as a premise. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  let Regular := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
  eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0
  let tangent := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
  let dx : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
  let dy : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  AffineSubspace.mk' p ((eval (fun i => p i) (pderiv 0 F) • dx +
  eval (fun i => p i) (pderiv 1 F) • dy).ker)
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
  L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
  ∀ p ∈ S, Regular F p → L ≠ tangent F p
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 5 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, Good S F L ∧ ∃ p ∈ S, p ∈ L ∧ ¬ Regular F p) →
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
  (A.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R2.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R2.H3
  unfold H2 at h2
  intro hP hQ Regular tangent Good d ε hε
  obtain ⟨N, hN⟩ := h2 hP hQ d ε hε
  exact ⟨N, fun n hn S hSn h5 F hF0 hF5 hFd hFS A hA =>
    hN n hn S hSn h5 F hF0 hF5 hFd hFS A hA (h1 S A (fun L hL => (hA L hL).1.1))⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R2_H3_R1
