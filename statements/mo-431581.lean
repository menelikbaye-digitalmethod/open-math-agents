import Mathlib

/-!
Source: https://mathoverflow.net/questions/431581
Credit: @joaonevess

The question states its claim as follows:
My claim is that there exist non-trivial solutions, i.e., $R\neq I$ and
$\alpha_k\neq 0$ so that the minimum value is $J_{\min}=0$.

The claim is read for the given vectors and axes with K = 3, universally over
those inputs. The discussion of random inputs reports experiments and supplies
no probability law or almost-sure hypothesis. Each axis is represented by
a unit direction, with its rotation given by the Rodrigues formula. A rotation
matrix R satisfies RᵀR = I and det R = 1. Angles are real and the source's
nonzero requirement is applied to each angle. The objective is the sum of
squared Euclidean coordinate differences, so attaining zero is equivalent
to attaining the minimum zero already observed by the asker.

The sole answer's closest-pair idea gives a counterexample. The first two
vectors are (4,3,0) and (3,4,0), rotated around the first and second coordinate
axes respectively. Each circle has positive radius. The two vectors are the
unique closest pair on their circles. Equality of the objective to zero
therefore forces R to fix these two linearly independent vectors, hence R = I.
The third axis and vector are also nonzero and give a positive-radius circle.
-/

namespace OMA.S_mo_431581

open Matrix BigOperators

noncomputable def axisRotate (u : Fin 3 → ℝ) (θ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => Real.cos θ * v i + Real.sin θ * (crossProduct u v) i +
    (1 - Real.cos θ) * dotProduct u v * u i

noncomputable def objective (v u : Fin 3 → Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (θ : Fin 3 → ℝ) : ℝ :=
  ∑ k, ∑ i, (v k i - R.mulVec (axisRotate (u k) (θ k) (v k)) i) ^ 2

theorem main : ∀ (v u : Fin 3 → Fin 3 → ℝ), (∀ k, dotProduct (u k) (u k) = 1) →
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (θ : Fin 3 → ℝ),
      R.transpose * R = 1 ∧ R.det = 1 ∧ R ≠ 1 ∧ (∀ k, θ k ≠ 0) ∧ objective v u R θ = 0 := by
  sorry

end OMA.S_mo_431581
