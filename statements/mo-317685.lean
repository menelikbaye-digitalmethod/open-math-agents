import Mathlib

/-!
# Fixed points with P ≻ 0 of a normalized Lyapunov iteration

Source: https://mathoverflow.net/questions/317685
Credit: @MBMMurad

Let A ∈ ℝⁿˣⁿ be Hurwitz stable (every eigenvalue has negative real part) and consider the iteration
X_{k+1} = P_k^{1/2} X_k P_k^{1/2} / tr(P_k^{1/2} X_k P_k^{1/2}) on unit-trace positive semidefinite
X_k, where P_k ⪰ 0 solves A P_k + P_k Aᵀ = -X_k and ·^{1/2} is the principal square root. The asker
notes that a fixed point exists by Brouwer and that one with P ≻ 0 exists when A + Aᵀ ≺ 0, and asks:
"Does there always (i.e., for any Hurwitz stable A) exist a fixed point X̄ ⪰ 0 of (1) such that P̄ ≻ 0,
where A P̄ + P̄ Aᵀ = -X̄?" We state the positive answer.

Conventions: n ≥ 1. Hurwitz stability is stated through complex eigenvectors of A. For Hurwitz A
the Lyapunov equation has exactly one solution, so "P̄ is the solution" is "P̄ satisfies it". The
principal square root of P̄ ⪰ 0 is the unique positive semidefinite S with S * S = P̄, so the fixed
point equation is X̄ · tr(S X̄ S) = S X̄ S, with tr(S X̄ S) ≠ 0 so that the quotient is defined.
-/

namespace OMA.S_mo_317685

open Matrix

/-- Every complex eigenvalue of the real matrix `A` has negative real part. -/
def IsHurwitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → μ.re < 0

/-- For every Hurwitz stable `A` there is a unit-trace `X ⪰ 0` with Lyapunov solution `P ≻ 0` that
is a fixed point of the normalized iteration (with `S` the principal square root of `P`). -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, IsHurwitz A →
    ∃ X P S : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef ∧ X.trace = 1 ∧ P.PosDef ∧ A * P + P * Aᵀ = -X ∧
      S.PosSemidef ∧ S * S = P ∧ (S * X * S).trace ≠ 0 ∧
      (S * X * S).trace • X = S * X * S := by
  sorry

end OMA.S_mo_317685
