import Mathlib
/-! # Two possible meanings of "totally real" submanifold
Source: https://mathoverflow.net/questions/377520

Usage is field-dependent, not a mathematical ordering of how standard the
terms are. In the Riemannian-submanifold convention, where "totally real"
means normality of the complex image, the term **purely real** (used by
B.-Y. Chen) denotes the trivial-intersection condition. In the
pseudoholomorphic-curve convention the latter is called **totally real**;
**anti-invariant** is an alternative name for the normality condition.
The theorem makes this dictionary precise: normality implies pure reality,
but pure reality need not imply normality even in flat Hermitian complex
two-space. The counterexample is a linear submanifold, so its tangent plane
is constant and equals the submodule itself.
-/
namespace OMA.S_mo_377520
abbrev V := Fin 4 → ℝ
/-- Multiplication by `i` in coordinates `(x₁,y₁,x₂,y₂)`. -/
def J (v : V) : V := ![-v 1, v 0, -v 3, v 2]
def metric (v w : V) : ℝ := ∑ k, v k * w k
/-- The complex image and the tangent plane intersect only at zero. -/
def PurelyReal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : E → E) (P : Submodule ℝ E) : Prop :=
  ∀ v ∈ P, j v ∈ P → v = 0
/-- The complex image of the tangent plane is normal to the tangent plane. -/
def AntiInvariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : E → E) (g : E → E → ℝ) (P : Submodule ℝ E) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, g (j v) w = 0
theorem main :
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] (j : E →ₗ[ℝ] E)
      (g : E → E → ℝ), (∀ v, j (j v) = -v) →
      (∀ v, g v v = 0 → v = 0) → ∀ P : Submodule ℝ E,
        AntiInvariant j g P → PurelyReal j P) ∧
    (∃ P : Submodule ℝ V,
      (∃ u v : V, LinearIndependent ℝ ![u, v] ∧ P = Submodule.span ℝ {u,v}) ∧
      PurelyReal J P ∧ ¬ AntiInvariant J metric P) := by sorry
end OMA.S_mo_377520
