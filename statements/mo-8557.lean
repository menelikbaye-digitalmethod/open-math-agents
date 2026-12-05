import Mathlib

/-!
# Transient behavior of the discrete-time Riccati equation

Source: https://mathoverflow.net/questions/8557 (Federico Ramponi, 11 December 2009).

Consider the discrete-time Riccati recursion arising from the Kalman filter error covariance:
$$P(t+1) = \mathcal{R}(P(t)) := A P(t) A^\top - A P(t) C^\top (C P(t) C^\top + R)^{-1} C P(t) A^\top + Q$$
with Kalman gain $K(P) := A P C^\top (C P C^\top + R)^{-1}$ and closed-loop predictor matrix
$F(P) := A - K(P) C$, for $A \in \mathbb{R}^{n \times n}$, $C \in \mathbb{R}^{p \times n}$,
$Q \in \mathbb{R}^{n \times n}$, and $R \in \mathbb{R}^{p \times p}$.

The question asks for transient results on $P(t)$ for all $t \ge 0$, in particular conditions
ensuring that $P(t)$ is stabilizing (i.e. $F(P(t))$ is Schur stable) for all $t \ge 0$ during
the transient. Following Bitmead–Gevers–Petersen–Kaye (1985), we formalize five results:
1. Completion-of-squares variational optimality, Joseph form, PSD preservation, and monotonicity
   of the Riccati operator $\mathcal{R}$.
2. The discrete Lyapunov stability lemma (a strict Lyapunov inequality implies Schur stability,
   exponential power decay, and quadratic contraction) and the Bitmead–Gevers–Petersen–Kaye
   transient monotonicity and all-time stability theorem: if $P_0 \succeq 0$, $Q \succ 0$,
   $R \succ 0$, and $P_0 \succeq \mathcal{R}(P_0)$, then $P(t)$ is monotonically decreasing,
   strictly positive definite, and $F(P(t))$ is Schur stable with $F(P(t))^k \to 0$ for all $t \ge 0$.
3. A constructive initial-condition criterion: any linear Lyapunov inequality with an arbitrary
   gain $L$ implies $P_0 \succeq \mathcal{R}(P_0)$ and hence all-time transient stability.
4. Convergence of the monotonically decreasing transient $P(t)$ to a positive definite stabilizing
   fixed point $P_\infty = \mathcal{R}(P_\infty)$ of the algebraic Riccati equation.
5. Sharpness of the hypothesis $P_0 \succeq \mathcal{R}(P_0)$: starting from $P_0 = 0$ yields a
   monotonically increasing sequence, and in dimension $1 \times 1$ with $A = [2], C = Q = R = [1]$,
   every $0 \le P_0 < 1$ fails transient stability at $t = 0$, whereas $P_0 = [5]$ satisfies
   $P_0 \succeq \mathcal{R}(P_0)$ and is stabilizing for all $t \ge 0$.
-/

open Matrix Filter Topology

namespace OMA.S_mo_8557

/-- The Kalman gain $K(P) = A P C^\top (C P C^\top + R)^{-1}$. -/
noncomputable def kalmanGain {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹

/-- The closed-loop predictor matrix $F(P) = A - K(P) C$. -/
noncomputable def closedLoop {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A - kalmanGain A C R P * C

/-- The discrete-time Riccati operator
$\mathcal{R}(P) = A P A^\top - A P C^\top (C P C^\top + R)^{-1} C P A^\top + Q$. -/
noncomputable def riccatiOp {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * P * Aᵀ - A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P * Aᵀ + Q

/-- The discrete-time Riccati recursion $P(0) = P_0$, $P(t+1) = \mathcal{R}(P(t))$. -/
noncomputable def riccatiIter {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => P₀
  | t + 1 => riccatiOp A C Q R (riccatiIter A C Q R P₀ t)

/-- A real square matrix is Schur stable if every complex eigenvalue has modulus strictly less
than `1`. -/
def IsSchurStable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 →
    M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1

/-- Complete transient theory of the discrete-time Riccati recursion:
1. Completion of squares, Joseph form, PSD preservation, and monotonicity of `riccatiOp`.
2. Discrete Lyapunov stability lemma and the Bitmead–Gevers–Petersen–Kaye monotone-decreasing
   transient stability theorem.
3. Constructive initial-condition criterion via a linear Lyapunov inequality.
4. Convergence of the monotonically decreasing transient to a stabilizing DARE fixed point.
5. Monotone-increasing behavior from `P₀ = 0` and an explicit `1 × 1` sharpness counterexample. -/
theorem main :
    -- (1) Completion of squares, Joseph form, PSD preservation, and monotonicity
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
        Q.PosSemidef → R.PosDef →
        (∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef →
          (C * P * Cᵀ + R).PosDef ∧
          (∀ L : Matrix (Fin n) (Fin p) ℝ,
            (A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q =
              riccatiOp A C Q R P +
                (L - kalmanGain A C R P) * (C * P * Cᵀ + R) * (L - kalmanGain A C R P)ᵀ) ∧
          riccatiOp A C Q R P =
            closedLoop A C R P * P * (closedLoop A C R P)ᵀ +
              kalmanGain A C R P * R * (kalmanGain A C R P)ᵀ + Q ∧
          (riccatiOp A C Q R P - Q).PosSemidef ∧
          (riccatiOp A C Q R P).PosSemidef ∧
          (∀ L : Matrix (Fin n) (Fin p) ℝ,
            ((A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q -
              riccatiOp A C Q R P).PosSemidef)) ∧
        (∀ P₁ P₂ : Matrix (Fin n) (Fin n) ℝ,
          P₁.PosSemidef → P₂.PosSemidef → (P₂ - P₁).PosSemidef →
          (riccatiOp A C Q R P₂ - riccatiOp A C Q R P₁).PosSemidef)) ∧
    -- (2a) Discrete Lyapunov stability lemma
    (∀ {n : ℕ} (F P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef → (P - F * P * Fᵀ).PosDef →
        IsSchurStable F ∧
        Tendsto (fun k : ℕ => F ^ k) atTop (nhds 0) ∧
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (v : Fin n → ℝ),
          dotProduct v (((F ^ k)ᵀ * P⁻¹ * (F ^ k)) *ᵥ v) ≤ ρ ^ k * dotProduct v (P⁻¹ *ᵥ v)) ∧
    -- (2b) Bitmead-Gevers-Petersen-Kaye monotone-decreasing transient stability theorem
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
        (P₀ : Matrix (Fin n) (Fin n) ℝ),
        P₀.PosSemidef → Q.PosDef → R.PosDef →
        (P₀ - riccatiOp A C Q R P₀).PosSemidef →
        ∀ t : ℕ,
          let Pt := riccatiIter A C Q R P₀ t
          let Ft := closedLoop A C R Pt
          (Pt - riccatiIter A C Q R P₀ (t + 1)).PosSemidef ∧
          (Pt - Q).PosSemidef ∧
          Pt.PosDef ∧
          (Pt - Ft * Pt * Ftᵀ - Q).PosSemidef ∧
          (Pt - Ft * Pt * Ftᵀ).PosDef ∧
          IsSchurStable Ft ∧
          Tendsto (fun k : ℕ => Ft ^ k) atTop (nhds 0)) ∧
    -- (3) Constructive initial-condition criterion via linear Lyapunov inequality
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
        (P₀ : Matrix (Fin n) (Fin n) ℝ),
        P₀.PosSemidef → Q.PosDef → R.PosDef →
        (∃ L : Matrix (Fin n) (Fin p) ℝ,
          (P₀ - ((A - L * C) * P₀ * (A - L * C)ᵀ + L * R * Lᵀ + Q)).PosSemidef) →
        (P₀ - riccatiOp A C Q R P₀).PosSemidef ∧
        ∀ t : ℕ,
          (riccatiIter A C Q R P₀ t - riccatiIter A C Q R P₀ (t + 1)).PosSemidef ∧
          IsSchurStable (closedLoop A C R (riccatiIter A C Q R P₀ t))) ∧
    -- (4) Convergence of monotone decreasing transient to a stabilizing DARE fixed point
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
        (P₀ : Matrix (Fin n) (Fin n) ℝ),
        P₀.PosSemidef → Q.PosDef → R.PosDef →
        (P₀ - riccatiOp A C Q R P₀).PosSemidef →
        ∃ P_inf : Matrix (Fin n) (Fin n) ℝ,
          Tendsto (riccatiIter A C Q R P₀) atTop (nhds P_inf) ∧
          (P_inf - Q).PosSemidef ∧
          P_inf.PosDef ∧
          riccatiOp A C Q R P_inf = P_inf ∧
          IsSchurStable (closedLoop A C R P_inf)) ∧
    -- (5) Monotone increasing from 0 and 1x1 sharpness counterexample
    ((∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
        Q.PosSemidef → R.PosDef →
        ∀ t : ℕ, (riccatiIter A C Q R 0 (t + 1) - riccatiIter A C Q R 0 t).PosSemidef) ∧
      let A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
      let C₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
      let Q₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
      let R₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
      (∀ p₀ : ℝ, 0 ≤ p₀ → p₀ < 1 →
        (!![p₀] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
        ¬ IsSchurStable (closedLoop A₁ C₁ R₁ !![p₀])) ∧
      ((!![(5 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
        (!![(5 : ℝ)] - riccatiOp A₁ C₁ Q₁ R₁ !![(5 : ℝ)]).PosSemidef ∧
        ∀ t : ℕ, IsSchurStable (closedLoop A₁ C₁ R₁ (riccatiIter A₁ C₁ Q₁ R₁ !![(5 : ℝ)] t)))) := by
  sorry

end OMA.S_mo_8557
