import Mathlib

/-!
# Countably decomposable von Neumann algebras

Source: https://mathoverflow.net/questions/243711
Credit: @ssepic

A von Neumann algebra is countably decomposable if every family of mutually orthogonal
nonzero projections is countable. The question: let `(x_n)` be a sequence of positive
elements of an arbitrary von Neumann algebra `𝓜` which increase weak* to `1` and let
`ε > 0`. Can we find a countably decomposable subalgebra `𝓜₀` and a sequence `(y_n)` in `𝓜₀`
such that `‖x_n - y_n‖ ≤ ε` for all `n`?

Conventions:
* `𝓜` is a von Neumann algebra acting on a complex Hilbert space `H` (Mathlib's
  `VonNeumannAlgebra H`; every von Neumann algebra is of this form, and the notions used are
  intrinsic). The subalgebra `𝓜₀` is a von Neumann subalgebra of `𝓜` (a `VonNeumannAlgebra H`
  contained in `𝓜`; it contains the common unit `1`).
* Projections are self-adjoint idempotents (`IsStarProjection`); `p, q` are orthogonal when
  `p * q = 0`.
* Positive and increasing refer to the operator order on `H →L[ℂ] H` (`0 ≤ x n`, `Monotone x`).
  "Increase weak* to `1`": for a bounded increasing sequence of positive operators, weak*
  (σ-weak) convergence is equivalent to weak operator convergence, so we state
  `⟪x n v, w⟫ → ⟪v, w⟫` for all `v, w ∈ H`.
-/

namespace OMA.S_mo_243711

open Filter Topology

/-- A von Neumann algebra is countably decomposable: every family of mutually orthogonal
nonzero projections in it is countable. -/
def CountablyDecomposable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∀ S : Set (H →L[ℂ] H), (∀ p ∈ S, p ∈ M ∧ IsStarProjection p ∧ p ≠ 0) →
    S.Pairwise (fun p q => p * q = 0) → S.Countable

/-- The answer to the question is yes. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (x : ℕ → H →L[ℂ] H),
      (∀ n, x n ∈ M) → (∀ n, 0 ≤ x n) → Monotone x →
      (∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w))) →
      ∀ ε : ℝ, 0 < ε →
        ∃ M₀ : VonNeumannAlgebra H, M₀ ≤ M ∧ CountablyDecomposable M₀ ∧
          ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε := by
  sorry

end OMA.S_mo_243711
