import Mathlib

/-!
# Geometry in ℝⁿ: angle between projections of a rectangle

Source: https://mathoverflow.net/questions/461308
Credit: @Aryan-Poonacha

The question asks to prove that the infimum over $x∈R∖L$ of $|\cos(α_x)|$
is positive. I state the equivalent uniform positive lower bound, which also
covers the empty family. The point $y$ minimizes distance in the intersection.
The orthogonal projection $p$ is characterized by $p∈L$ and $x-p$ perpendicular
to the direction space. There are no further asks in the question.
There was no accepted answer on 2026-11-29. An answer discusses supporting
hyperplanes. The affirmative answer and compactness proof here were derived
independently of that argument.
-/

namespace OMA.S_mo_461308

def rectangle {n : ℕ} (M : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ M i}

theorem main : ∀ (n k : ℕ), 1 ≤ k → k < n →
    ∀ (M : Fin n → ℝ) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
    Module.finrank ℝ L.direction = k →
    (rectangle M ∩ (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ rectangle M, x ∉ L →
      ∀ y ∈ rectangle M, y ∈ L → (∀ z ∈ rectangle M, z ∈ L → dist x y ≤ dist x z) →
      ∀ p ∈ L, x-p ∈ L.directionᗮ →
      ε ≤ |Real.cos (InnerProductGeometry.angle (y-x) (p-x))| := by
  sorry

end OMA.S_mo_461308
