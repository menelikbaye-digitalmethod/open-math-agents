import Mathlib

/-!
# Clarke generalized Jacobian of an inverse function

Source: https://mathoverflow.net/questions/266717
Credit: @pankajarm

What is stated:
Refutation of the conjectured inverse formula for Clarke's generalized Jacobian.
Specifically, it is NOT true in general that for every Lipschitz bijection
`f : ℝⁿ → ℝⁿ` with Lipschitz inverse `g` such that every matrix in the Clarke
generalized Jacobian `∂f(x)` is invertible, we have
`∂g(f(x)) = conv {M⁻¹ | M ∈ ∂f(x)}`.

Reading choices:
- We model `X = ℝⁿ` as `Fin n → ℝ` (whose standard sup norm is bi-Lipschitz
  equivalent to the Euclidean norm, so Lipschitzness, differentiability, limits
  of Fréchet derivatives, and Clarke's generalized Jacobian coincide).
- Clarke's generalized Jacobian `clarkeJacobian f x` is defined literally as in
  the question: the convex hull over `ℝ` of all limits of `fderiv ℝ f (u i)`
  along sequences `u i → x` of differentiability points of `f`.
- Invertibility of a Jacobian `M : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)` is expressed
  via `IsUnit M`, and `{M⁻¹ | M ∈ ∂f(x)}` is written `{N | ∃ M ∈ ∂f(x), M * N = 1 ∧ N * M = 1}`.
- We evaluate the inverse Jacobian at `f x` (the question writes `x` by slight
  abuse of notation; in our counterexample `f 0 = 0`, so `f x = x = 0` and both
  readings coincide).
- Refuting the identity for global Lipschitz bijections refutes it a fortiori
  for local Lipschitz inverses on a neighborhood of `x`.

Asks left out:
- The secondary open-ended follow-up asking for special cases where the formula
  holds.

How it is settled:
Refuted by an explicit piecewise-linear globally Lipschitz bijection
`f : ℝ² → ℝ²` with `f(0) = 0`, four lower-triangular linear pieces
`M₀ = [[1,0],[0,1]]`, `M₁ = [[2,0],[0,1]]`, `M₂ = [[2,0],[1,2]]`,
`M₃ = [[1,0],[0,2]]` (so every element of `∂f(0)` is lower-triangular with
diagonal entries `≥ 1`, hence invertible), where every `N ∈ ∂(f⁻¹)(0)` satisfies
`N₁₁ - 2 N₁₀ ≤ 1` whereas `M = (M₀ + M₂)/2 ∈ ∂f(0)` has `(M⁻¹)₁₁ - 2 (M⁻¹)₁₀ = 10/9 > 1`.
-/

namespace OMA.S_mo_266717

def clarkeJacobian {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Set ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  convexHull ℝ {L | ∃ u : ℕ → (Fin n → ℝ),
    Filter.Tendsto u Filter.atTop (nhds x) ∧
    (∀ i, DifferentiableAt ℝ f (u i)) ∧
    Filter.Tendsto (fun i => fderiv ℝ f (u i)) Filter.atTop (nhds L)}

theorem main :
    ¬ ∀ (n : ℕ) (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ),
      (∃ K, LipschitzWith K f) →
      (∃ K, LipschitzWith K g) →
      Function.LeftInverse g f →
      Function.RightInverse g f →
      (∀ M ∈ clarkeJacobian f x, IsUnit M) →
      clarkeJacobian g (f x) =
        convexHull ℝ {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} := by
  sorry

end OMA.S_mo_266717
