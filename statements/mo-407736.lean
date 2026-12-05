import Mathlib

/-!
# Coercivity of an integral operator in control theory

Source: https://mathoverflow.net/questions/407736
Credit: @CydeWeys

Let `A ∈ C([0, 1]; ℝ^{d × n})`. For each matrix `K ∈ ℝ^{n × d}`, let `Σ^K : [0, 1] → ℝ^{d × d}`
satisfy the Lyapunov matrix ODE

  `d/dt Σ^K_t = (A_t K) Σ^K_t + Σ^K_t (A_t K)ᵀ`,   `Σ^K_0 = I_d`,

and consider the integral operator `T(K) = ∫_0^1 tr(Kᵀ K Σ^K_t) dt` (coming from the control
energy `tr(K Σ^K_t Kᵀ)` of the linear closed-loop state covariance `Σ^K_t`, typed as
`Kᵀ * K * Σ^K_t` so that `K : ℝ^{n × d}` and `Σ^K_t : ℝ^{d × d}` multiply for all `n, d`).
The question asks whether `T` is coercive, i.e., `T(K) → ∞` as `‖K‖ → ∞`.
-/

namespace OMA.S_mo_407736

open scoped Matrix

/-- `Sigma` solves the Lyapunov matrix ODE on `[0, 1]` for matrix `K` and coefficient `A`. -/
def SolvesLyapunov {n d : ℕ} (A : ℝ → Matrix (Fin d) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin d) ℝ) (Sigma : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Sigma 0 = 1 ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt Sigma (A t * K * Sigma t + Sigma t * (A t * K)ᵀ) (Set.Icc 0 1) t

/-- Coercivity (and well-posedness) of the control-theory integral operator `T`: for every
continuous `A` on `[0, 1]` and every `K`, a Lyapunov ODE solution exists, and for any choice of
solutions `Sigma K`, `T(K) = ∫_0^1 tr(Kᵀ K Σ^K_t) dt → ∞` as `‖K‖ → ∞`. -/
theorem main :
    ∀ (n d : ℕ) (A : ℝ → Matrix (Fin d) (Fin n) ℝ),
      ContinuousOn A (Set.Icc 0 1) →
      (∀ K : Matrix (Fin n) (Fin d) ℝ, ∃ Sigma, SolvesLyapunov A K Sigma) ∧
      (∀ Sigma : Matrix (Fin n) (Fin d) ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ,
        (∀ K, SolvesLyapunov A K (Sigma K)) →
        Filter.Tendsto
          (fun K => ∫ t in (0 : ℝ)..1, Matrix.trace (Kᵀ * K * Sigma K t))
          (Filter.cocompact (Matrix (Fin n) (Fin d) ℝ)) Filter.atTop) := by
  sorry

end OMA.S_mo_407736
