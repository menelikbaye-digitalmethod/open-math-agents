import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3
import Mathlib

/-!
# Steiner Four-Line Packing and Univariate Bézout Restriction (`R3`) for `Erdos101.R1.H2.R1.H1.R3.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

/-- Steiner pair-packing bound for four-point lines of `S`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Univariate Bézout root bound along any parameterized line not contained in `F = 0`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Quadruple-line curve rigidity equipped with Steiner packing and univariate Bézout. -/
def H3 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  (∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  (∀ (p₀ v : ℝ²) (t₀ : ℝ), eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
    ∀ R : Finset ℝ, (R.filter (fun t : ℝ => eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ε * (n : ℝ)^2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
    {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 h3 d ε hε
  obtain ⟨N, hN⟩ := h3 d ε hε
  refine ⟨N, fun n hn S hSn hnc F hF h4 hd hvan hdense => ?_⟩
  exact hN n hn S hSn hnc (h1 S) F hF h4 hd hvan (h2 d F hd) hdense

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R3
