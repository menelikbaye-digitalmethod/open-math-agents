import Mathlib

/-!
# The canonical real Stiefel injectivity radius

The source asks whether the Rentmeesters bound is sharp and gives the conjectured
replacement as the first positive root of sin(x) + x cos(x), multiplied by √2.
We use p for the frame size and k for the codimension. The standard frame
suffices by homogeneity. Tangent coordinates and the matrix-exponential model
are the canonical-metric specialization of the site's arxiv-2403.02079 statement.
-/

namespace OMA.S_arxiv_2403_03782

open scoped BigOperators Matrix.Norms.Frobenius

abbrev TangentCoords (p k : ℕ) :=
  Matrix (Fin p) (Fin p) ℝ × Matrix (Fin k) (Fin p) ℝ

abbrev Frame (p k : ℕ) := Matrix (Fin p ⊕ Fin k) (Fin p) ℝ

def standardFrame (p k : ℕ) : Frame p k :=
  fun i j => if i = Sum.inl j then 1 else 0

def isTangent {p k : ℕ} (v : TangentCoords p k) : Prop :=
  v.1.transpose = -v.1

noncomputable def speed {p k : ℕ} (v : TangentCoords p k) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, (v.1 i j) ^ 2) / 2 + ∑ i, ∑ j, (v.2 i j) ^ 2)

noncomputable def stiefelExp {p k : ℕ} (v : TangentCoords p k) : Frame p k :=
  NormedSpace.exp (Matrix.fromBlocks v.1 (-v.2.transpose) v.2 0) * standardFrame p k

def singular {p k : ℕ} (v : TangentCoords p k) : Prop :=
  ∃ w : TangentCoords p k, isTangent w ∧ w ≠ 0 ∧
    HasDerivAt (fun t : ℝ => stiefelExp (v + t • w)) (0 : Frame p k) 0

def tangentBall (p k : ℕ) (r : ℝ) : Set (TangentCoords p k) :=
  {v | isTangent v ∧ speed v < r}

/-- The supremal radius of an open ball on which the exponential is injective
and has injective tangent differential. Both conditions use the standard frame. -/
noncomputable def injectivityRadius (p k : ℕ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ Set.InjOn stiefelExp (tangentBall p k r) ∧
    ∀ v ∈ tangentBall p k r, ¬ singular v}

/-- The root in (π/2, π) is unique; this is Conjecture 8.14 of
Absil and Mataigne restricted to the canonical metric, as identified in
Section 6 of Stoye and Zimmermann, arXiv:2403.03782. -/
theorem main :
    ∃ x : ℝ, Real.pi / 2 < x ∧ x < Real.pi ∧ Real.sin x + x * Real.cos x = 0 ∧
      ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → injectivityRadius p k = Real.sqrt 2 * x := by
  sorry

end OMA.S_arxiv_2403_03782
