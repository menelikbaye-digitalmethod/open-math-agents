import Mathlib

/-! # Connection vs Exponential preserving maps
Source: https://mathoverflow.net/questions/469328

A constant Christoffel symbol `Γ` on the real plane defines the linear
connection `∇_X Y(p) = DY(p)(X(p)) + Γ(X(p),Y(p))`. The converse to
exponential equivariance for affine transformations is tested without a
torsion-free hypothesis. -/

namespace OMA.S_mo_469328

abbrev E := ℝ × ℝ

def Geodesic (Γ : E →ₗ[ℝ] E →ₗ[ℝ] E) (c : ℝ → E) : Prop :=
  ∀ t, DifferentiableAt ℝ c t ∧
    HasDerivAt (deriv c) (-Γ (deriv c t) (deriv c t)) t

noncomputable def Cov (Γ : E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y : E → E) (p : E) : E :=
  fderiv ℝ Y p (X p) + Γ (X p) (Y p)

def Push (A : E ≃L[ℝ] E) (X : E → E) (p : E) : E := A (X (A.symm p))

theorem main :
    ∀ (Γ : E →ₗ[ℝ] E →ₗ[ℝ] E) (A : E ≃L[ℝ] E)
      (exp : E → E → E),
      (∀ p v, ∃! c : ℝ → E, Geodesic Γ c ∧ c 0 = p ∧ deriv c 0 = v) →
      (∀ p v c, Geodesic Γ c → c 0 = p → deriv c 0 = v → c 1 = exp p v) →
      (∀ p v, A (exp p v) = exp (A p) (A v)) →
      ∀ X Y : E → E, ContDiff ℝ ⊤ X → ContDiff ℝ ⊤ Y →
        ∀ p, A (Cov Γ X Y p) = Cov Γ (Push A X) (Push A Y) (A p) := by sorry

end OMA.S_mo_469328
