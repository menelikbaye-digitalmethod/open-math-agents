import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2
import Mathlib

/-!
# Pair counting for four-point lines as a premise (`Erdos101.R1.H2.R1.H1.R3.H2.R2.H2.R2`)

`H1` is the double-counting bound for four-point lines: every four-point line of `S` carries
six unordered pairs of points of `S`, and two distinct lines share at most one point, so any
family `A` of four-point lines satisfies `12 * A.card ≤ S.card * (S.card - 1)`.

`H2` is the step with this bound for the full set of four-point lines of `S` available as a
premise (it caps the number of four-point lines by `n ^ 2 / 12`, so only densities `ε < 1 / 12`
are substantive). The glue applies `H1` to the finite set of four-point lines of `S`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial

/-- Double counting of point pairs on four-point lines. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * (S.card - 1)

/-- The step with the pair-counting bound for `S` as a premise. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ε * (n : ℝ)^2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
          {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨N, hN⟩ := h2 d ε hε
  refine ⟨N, fun n hn S hSn h5 hM F hFi hF4 hFd hFS hcard => ?_⟩
  have hfin := OMA.R_Erdos101_erdos_101_R1.four_lines_finite S
  have hpair : 12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact h1 S hfin.toFinset (fun L hL => hfin.mem_toFinset.mp hL)
  exact hN n hn S hSn h5 hM hpair F hFi hF4 hFd hFS hcard

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R2
