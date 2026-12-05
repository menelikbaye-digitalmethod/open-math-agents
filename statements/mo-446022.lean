import Mathlib

/-!
# Positive definitness of $f(|x|^\gamma)$, $0<\gamma<1$

Source: https://mathoverflow.net/questions/446022
Credit: @thomasfredrickson

The question: let `f` be a positive definite function on `ℝ^d` which is radial, `f(x) = g(|x|)`.
Show that `x ↦ g(|x|^γ)` is positive definite for `0 < γ < 1`. (The post's update makes clear the
dimension `d` is fixed: Schoenberg's characterization for all dimensions is quoted as not applying.)

Formalization notes:
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with `d ≥ 1`, and `|x|` is the Euclidean norm.
* A function `φ : ℝ^d → ℝ` is positive definite in the sense of Bochner (as in the post's cited notes
  of Fasshauer): for all points `x_1, …, x_n`, the matrix `[φ(x_i - x_j)]` is positive semidefinite,
  i.e. `∑ c_i c_j φ(x_i - x_j) ≥ 0`. For real-valued `φ` this is equivalent to the complex version.
* The radial function is `f(x) = g(‖x‖)` with `g : ℝ → ℝ` (only its values on `[0, ∞)` matter);
  `f` is additionally assumed continuous, as in the cited theorem.
* `‖x‖ ^ γ` is the real power `Real.rpow`.
-/

namespace OMA.S_mo_446022

/-- `φ` is positive definite: every matrix `[φ (x i - x j)]` is positive semidefinite. -/
def IsPositiveDefinite {E : Type*} [AddGroup E] (φ : E → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E), (Matrix.of fun i j => φ (x i - x j)).PosSemidef

theorem main : ∀ (d : ℕ), 0 < d → ∀ (g : ℝ → ℝ) (γ : ℝ), 0 < γ → γ < 1 →
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => g ‖x‖) →
    IsPositiveDefinite (fun x : EuclideanSpace ℝ (Fin d) => g ‖x‖) →
    IsPositiveDefinite (fun x : EuclideanSpace ℝ (Fin d) => g (‖x‖ ^ γ)) := by
  sorry

end OMA.S_mo_446022
