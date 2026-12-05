import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1

-- Reduction Erdos101.erdos_101.R1.H2.R1.H1.R3 of Erdős Problem 101
-- Credit: @Salofe

/-!
# Weak Bézout plus Elekes–Szabó rigidity

The node bounds four-point lines on an irreducible curve of degree at least four.
We split it into two independent statements.

* `H1` (weak Bézout): an irreducible plane curve meets any nonzero curve that it does
  not divide in only finitely many points. This is a classical algebraic fact; it
  follows from Gauss's lemma and the resultant identity in one variable.
* `H2` (rigidity in the form of Elekes and Szabó, *On Triple Lines and Cubic Curves*):
  if a large point set with no five collinear points on an irreducible curve of
  degree at least four spans a quadratic number of four-point lines, then the curve
  has infinitely many points in common with a nonzero curve of degree at most three.

`main` combines them: by `H1` the irreducible curve must divide the cubic, which is
impossible for degree reasons.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3

open EuclideanGeometry MvPolynomial

/-- Weak Bézout: two plane curves without a common component meet in finitely many
points. Here the first curve is irreducible, so having no common component means
that it does not divide the second. -/
def H1 : Prop :=
  ∀ F P : MvPolynomial (Fin 2) ℝ, Irreducible F → P ≠ 0 → ¬ F ∣ P →
    {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Finite

/-- Elekes–Szabó rigidity for quadruple lines: a dense family of four-point lines on an
irreducible curve of degree from four to `d` forces the curve to share infinitely many
points with a curve of degree at most three. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ε * (n : ℝ)^2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
          {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1.H1 := by
  intro h1 h2 d ε hε
  obtain ⟨N, hN⟩ := h2 d ε hε
  refine ⟨N, fun n hn S hS hcap F hF h4 hd hzero => ?_⟩
  by_contra hdense
  obtain ⟨P, hP, hP3, hinf⟩ := hN n hn S hS hcap F hF h4 hd hzero (lt_of_not_ge hdense)
  have hdvd : F ∣ P := by
    by_contra hnd
    exact hinf (h1 F P hF hP hnd)
  have hle := totalDegree_le_of_dvd_of_isDomain hdvd hP
  omega

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3
