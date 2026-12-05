import Mathlib

/-!
# Trace and determinant of the Jacobian at the positive equilibrium of a SIRS model

Source: https://arxiv.org/abs/2609.38874, Proposition 3.1, case (1), with equations (19)-(21)
(Pei Yu, Wanyue Tang and Yanni Zeng, "A codimension-5 Hopf bifurcation yielding 5 limit cycles in
a SIRS epidemic model with nonlinear incidence rate")

The normalized SIRS system (13) of the paper is
  dx/dt = K x^p / (1 + B x^q) * (1 / X - x - s y) - r x,   dy/dt = x - y,
with real exponents p > 0, q ≥ 0 and parameters X > 0, B ≥ 0, s > 0, s < r < s + 1, where
X < 1 / (s + 1) by (11) and K = r (1 + B) X / X₁ with X₁ = 1 - (s + 1) X by (15) and (19).

Formalized here: the point E₁ = (1, 1) is an equilibrium; the vector field is differentiable
there, and its Jacobian matrix J has the trace and determinant given in the first and last lines
of (21); and in case (1) of Proposition 3.1, that is for 0 < p ≤ 1, the trace is negative and the
determinant is positive, so that every root of the characteristic equation (20),
lambda^2 - Tr lambda + det = 0, has negative real part.

Modelling notes. The Jacobian is the matrix of the Fréchet derivative of the vector field on
`Fin 2 → ℝ`; real powers are `Real.rpow`. The paper concludes from these inequalities, by the
Routh-Hurwitz criterion, that E₁ is locally asymptotically stable; that dynamical conclusion is
not part of this statement, only the Routh-Hurwitz conditions and the resulting location of the
eigenvalues are. Cases (2)-(7) of Proposition 3.1 and its Hopf bifurcation claim are not
stated, and neither is the main theorem of the paper on five limit cycles.
-/

namespace OMA.S_arxiv_2609_38874

/-- The right-hand side of system (13) of the paper at the point `v = (x, y)`, with the
coefficient `K` already replaced by its value `r (1 + B) X / (1 - (s + 1) X)` from (19). -/
noncomputable def field (p q X B s r : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![r * (1 + B) * X / (1 - (s + 1) * X) * v 0 ^ p / (1 + B * v 0 ^ q) * (1 / X - v 0 - s * v 1)
      - r * v 0,
    v 0 - v 1]

theorem main : ∀ p q X B s r : ℝ, 0 < p → 0 ≤ q → 0 < X → X < 1 / (s + 1) → 0 ≤ B → 0 < s →
    s < r → r < s + 1 →
    field p q X B s r ![1, 1] = 0 ∧
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (field p q X B s r) (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
        ![1, 1] ∧
      J.trace = -(1 / ((1 + B) * (1 - (s + 1) * X))) *
        (B * q * r * (1 - (s + 1) * X) +
          r * (1 + B) * ((1 / r + 1 - p) * (1 - (s + 1) * X) + X)) ∧
      J.det = r / ((1 + B) * (1 - (s + 1) * X)) *
        (B * q * (1 - (s + 1) * X) + (B + 1) * (1 - p * (1 - (s + 1) * X))) ∧
      (p ≤ 1 → J.trace < 0 ∧ 0 < J.det ∧
        ∀ μ : ℂ, μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 → μ.re < 0) := by
  sorry

end OMA.S_arxiv_2609_38874
