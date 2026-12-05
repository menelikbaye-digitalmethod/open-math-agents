import Mathlib

open scoped Matrix Topology

namespace OMA.S_mo_402547

/-- A real square matrix `M` is Hurwitz, i.e. the linear system `ẋ = M x` is asymptotically
stable: `exp (t • M) → 0` as `t → ∞`. (Equivalently, every eigenvalue of `M` has negative real
part.) -/
def IsHurwitz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Filter.Tendsto (fun t : ℝ => NormedSpace.exp (t • M)) Filter.atTop (𝓝 0)

/-- `P` is a stabilizing solution of the continuous-time algebraic Riccati equation
`Aᵀ P + P A - P B R⁻¹ Bᵀ P = -Q` of the LQR problem: `P` is symmetric, solves the equation, and
the optimal closed-loop matrix `A - B K`, with feedback gain `K = R⁻¹ Bᵀ P`, is Hurwitz. -/
def IsStabilizingSolution {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Pᵀ = P ∧ Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P = -Q ∧ IsHurwitz (A - B * (R⁻¹ * Bᵀ * P))

open scoped Matrix.Norms.Operator in
/-- MathOverflow 402547: is the stabilizing solution `P*(Q, R)` of the algebraic Riccati equation
differentiable with respect to the weights `Q, R`, and what is its gradient?

Answer: yes. Let `Q₀ ≻ 0`, `R₀ ≻ 0` and let `P₀` be a stabilizing solution at `(Q₀, R₀)` (it
exists when `(A, B)` is stabilizable). Then there is a map `F` with `F (Q₀, R₀) = P₀` such that, for
every symmetric `(Q, R)` near `(Q₀, R₀)`, the stabilizing solution for `(Q, R)` exists, is unique,
and equals `F (Q, R)`; `F` is (Fréchet) differentiable at `(Q₀, R₀)`, and its derivative
`dP = DF (Q₀, R₀) (dQ, dR)` is the solution of the Lyapunov equation
`(A - B K)ᵀ dP + dP (A - B K) + dQ + Kᵀ dR K = 0`, where `K = R₀⁻¹ Bᵀ P₀`. -/
theorem main : ∀ {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (R₀ : Matrix (Fin q) (Fin q) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ),
    Q₀.PosDef → R₀.PosDef → IsStabilizingSolution A B Q₀ R₀ P₀ →
    ∃ F : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ → Matrix (Fin n) (Fin n) ℝ,
      F (Q₀, R₀) = P₀ ∧ DifferentiableAt ℝ F (Q₀, R₀) ∧
      (∀ (dQ : Matrix (Fin n) (Fin n) ℝ) (dR : Matrix (Fin q) (Fin q) ℝ),
        (A - B * (R₀⁻¹ * Bᵀ * P₀))ᵀ * fderiv ℝ F (Q₀, R₀) (dQ, dR) +
          fderiv ℝ F (Q₀, R₀) (dQ, dR) * (A - B * (R₀⁻¹ * Bᵀ * P₀)) + dQ +
          (R₀⁻¹ * Bᵀ * P₀)ᵀ * dR * (R₀⁻¹ * Bᵀ * P₀) = 0) ∧
      ∀ᶠ QR in 𝓝 (Q₀, R₀), QR.1ᵀ = QR.1 → QR.2ᵀ = QR.2 →
        ∀ P, IsStabilizingSolution A B QR.1 QR.2 P ↔ P = F QR := by
  sorry

end OMA.S_mo_402547
