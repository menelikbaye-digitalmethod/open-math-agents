import Mathlib

/-! # Covariant derivative of constrained velocity with bounded slip
Source: https://mathoverflow.net/questions/458042

We use an orthonormal frame along the curve. In this frame any metric
connection has a skew-adjoint connection matrix K(t), and the covariant
derivative of a vector field v along the curve is v' + K v. Thus the first
assertion applies to general metric covariant derivatives, not just to the
flat connection. The vectors a_i are the moving annihilator frame and v is
the velocity expressed in this frame.

The second assertion refutes the proposed annihilator-valued acceleration
and any bound inferred from bounded velocity/slip alone: in the standard
flat plane B is the horizontal axis, A its vertical orthogonal complement,
a=(0,1), b=(1,0), and the slip is the arbitrary constant d. The acceleration
has zero vertical component and an arbitrarily large positive horizontal
component. In these coordinates μ=(0,1), μ⁺d=(0,d).
-/

namespace OMA.S_mo_458042

/-- Covariant differentiation along a curve, expressed in an orthonormal frame. -/
noncomputable def along {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℝ → E →L[ℝ] E) (v : ℝ → E) (t : ℝ) : E :=
  deriv v t + K t (v t)

/-- The differentiated slip condition and the failure of the claimed
normality/boundedness conclusions without additional dynamical equations. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (K : ℝ → E →L[ℝ] E)
      (hmetric : ∀ t u z, inner ℝ (K t u) z + inner ℝ u (K t z) = 0)
      (v : ℝ → E) (m : ℕ) (a : Fin m → ℝ → E) (δ : Fin m → ℝ → ℝ)
      (t : ℝ),
      DifferentiableAt ℝ v t →
      (∀ i, DifferentiableAt ℝ (a i) t) →
      (∀ i s, inner ℝ (a i s) (v s) = δ i s) →
      ∀ i, inner ℝ (a i t) (along K v t) =
        deriv (δ i) t - inner ℝ (along K (a i) t) (v t)) ∧
    (∀ d : ℝ, |d| ≤ 1 → ∀ M : ℝ, ∃ γ : ℝ → ℝ × ℝ, ∃ p : ℝ → ℝ,
      Differentiable ℝ γ ∧ Differentiable ℝ (deriv γ) ∧
      (∀ t, |p t| ≤ 1 ∧ deriv γ t = (p t, d)) ∧
      (deriv (deriv γ) 0).2 = 0 ∧
      max M 0 < (deriv (deriv γ) 0).1) := by
  sorry

end OMA.S_mo_458042
