import Mathlib

/-!
# Sharp comparison for concave singular-value penalties under compression

Source: https://mathoverflow.net/questions/222477

For a normalized nondecreasing concave penalty on the nonnegative line,
the displayed comparison holds for every pair of rank-r orthogonal
projections whenever the multiplier is at least negative one. The result
allows arbitrary contractions whose compression has rank at most r.
The comparison splits the singular values of the matrix into its first r
and its remaining values. These are the penalties of the two parts of its
own singular-value truncation. The threshold is sharp for every penalty
that is positive at one, using two orthogonal rank-one projections.
-/

open Set Module
open scoped BigOperators

namespace OMA.S_mo_222477

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def penalty (p : ℝ → ℝ) (B : E →ₗ[ℝ] F) : ℝ :=
  ∑ i ∈ Finset.range (finrank ℝ E), p (B.singularValues i)

def leadingPenalty (p : ℝ → ℝ) (B : E →ₗ[ℝ] F) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, p (B.singularValues i)

def trailingPenalty (p : ℝ → ℝ) (B : E →ₗ[ℝ] F) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (finrank ℝ E), p (B.singularValues (r+i))

def comparison (p : ℝ → ℝ) (ξ : ℝ) (B T : E →ₗ[ℝ] F) (r : ℕ) : Prop :=
  ξ * penalty p T - penalty p (B-T) ≤
    ξ * leadingPenalty p B r - trailingPenalty p B r

theorem main :
    (∀ (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (p : ℝ → ℝ) (ξ : ℝ) (B : E →ₗ[ℝ] F) (P : F →ₗ[ℝ] F) (Q : E →ₗ[ℝ] E) (r : ℕ),
      p 0 = 0 → MonotoneOn p (Ici 0) → ConcaveOn ℝ (Ici 0) p → -1 ≤ ξ →
      (∀ x, ‖P x‖ ≤ ‖x‖) → (∀ x, ‖Q x‖ ≤ ‖x‖) →
      finrank ℝ (P ∘ₗ B ∘ₗ Q).range ≤ r → comparison p ξ B (P ∘ₗ B ∘ₗ Q) r) ∧
    (∀ (lam : ℝ) (q dq : ℝ → ℝ), q 0 = 0 → ContinuousOn q (Ici 0) →
      ConcaveOn ℝ (Ici 0) q → (∀ t > 0, HasDerivAt q (dq t) t ∧ -lam ≤ dq t) →
      (let p := fun t => lam * t + q t
       p 0 = 0 ∧ MonotoneOn p (Ici 0) ∧ ConcaveOn ℝ (Ici 0) p)) ∧
    (∀ (p : ℝ → ℝ) (ξ : ℝ), p 0 = 0 → 0 < p 1 → ξ < -1 →
      ∃ (B P : Plane →ₗ[ℝ] Plane), B.adjoint = B ∧ B ∘ₗ B = B ∧ finrank ℝ B.range = 1 ∧
        P.adjoint = P ∧ P ∘ₗ P = P ∧ finrank ℝ P.range = 1 ∧
        ¬comparison p ξ B (P ∘ₗ B ∘ₗ P) 1) := by
  sorry

end
end OMA.S_mo_222477
