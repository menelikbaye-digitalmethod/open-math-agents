import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A C² small autonomous Hamiltonian has only constant 1-periodic orbits

Source: https://mathoverflow.net/questions/55547

Let `E` be a finite-dimensional real inner product space equipped with a compatible symplectic
structure `ω u v = ⟪J u, v⟫_ℝ`, where `J : E →L[ℝ] E` is skew-adjoint (`⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ`)
and satisfies `J (J x) = -x`. For a `C²` autonomous Hamiltonian `h : E → ℝ`, its symplectic
gradient `X : E → E` satisfies `ω (X x) v = dh_x(v)`, i.e. `⟪J (X x), v⟫_ℝ = fderiv ℝ h x v`.

By Yorke's theorem, if `‖D(∇ h)(x)‖ ≤ L < 2π` everywhere on `E`, then every 1-periodic orbit
`γ : ℝ → E` of `X` (`γ'(t) = X(γ(t))` and `γ(t + 1) = γ(t)`) is constant.
-/

namespace OMA.S_mo_55547

open scoped Gradient InnerProductSpace

/-- Yorke's theorem for autonomous Hamiltonians on a symplectic Euclidean space: if `h` is `C²`
with Hessian norm bounded by `L < 2π`, then every 1-periodic orbit of its symplectic gradient `X`
is constant. -/
theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (J : E →L[ℝ] E),
      (∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) →
      (∀ x : E, J (J x) = -x) →
      ∀ (h : E → ℝ), ContDiff ℝ 2 h →
      ∀ (L : ℝ), L < 2 * Real.pi →
      (∀ x : E, ‖fderiv ℝ (gradient h) x‖ ≤ L) →
      ∀ (X : E → E), (∀ x v : E, ⟪J (X x), v⟫_ℝ = fderiv ℝ h x v) →
      ∀ (γ : ℝ → E), (∀ t : ℝ, HasDerivAt γ (X (γ t)) t) →
      (∀ t : ℝ, γ (t + 1) = γ t) →
      ∀ t : ℝ, γ t = γ 0 := by
  sorry

end OMA.S_mo_55547
