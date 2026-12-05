import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Shape-related vector fields

Source: https://mathoverflow.net/questions/224579/shape-related-vector-fields
(Ali Taghavi, 26 Nov 2015; CC BY-SA 4.0).
Credit: @dzako

Question: Assume that `M` is a surface in `ℝ³` with shape operator `S`. A vector field `X` on `M`
is shape-related to `Y` if `S(X) = Y`. Given two smooth vector fields `X, Y` on `S²` with the same
singular points, is there always a smooth surface `M ⊂ ℝ³`, diffeomorphic to `S²` via a
diffeomorphism `φ : M → S²`, such that `φ*(X)` is shape-related to `φ*(Y)`?

Conventions:
* `ℝ³` is modeled as `Fin 3 → ℝ` with standard inner product `dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2`,
  and `sphere2 = {x : Fin 3 → ℝ | dot3 x x = 1}` is the unit sphere `S²`.
* Smooth vector fields on `S²` are represented by smooth maps `X : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
  tangent to `S²` (`∀ x ∈ sphere2, dot3 x (X x) = 0`), since every smooth vector field on `S²`
  admits a smooth extension to `ℝ³`.
* A smooth surface `M ⊂ ℝ³` diffeomorphic to `S²` via `φ : M → S²` is parameterized by the smooth
  embedding `ψ = φ⁻¹ : S² → ℝ³` (smooth on an open neighborhood `U ⊇ S²`, injective on `S²`, and
  an immersion on `T_x S² = {v | dot3 x v = 0}`), equipped with a smooth Gauss unit normal field
  `N : U → ℝ³` (`dot3 (N x) (N x) = 1` and `dot3 (N x) (dψ_x v) = 0` for `v ∈ T_x S²`).
* Under `ψ = φ⁻¹`, the pulled-back fields are `(φ* X)(ψ(x)) = dψ_x(X(x))` and
  `(φ* Y)(ψ(x)) = dψ_x(Y(x))`, and the shape operator acts by `S(dψ_x(w)) = ∇_{dψ_x(w)} N̂ = dN_x(w)`
  (and replacing `N` by `-N` covers the opposite sign convention `S = -∇ N̂`). Thus
  `S(φ* X) = φ* Y` is equivalent to `∀ x ∈ sphere2, fderiv ℝ N x (X x) = fderiv ℝ ψ x (Y x)`.
* `main` states the affirmative answer to MathOverflow 224579.
-/

namespace OMA.S_mo_224579

open scoped ContDiff

/-- Standard Euclidean dot product on `ℝ³ = Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The unit sphere `S² ⊂ ℝ³`. -/
def sphere2 : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | dot3 x x = 1}

/-- A map `X : ℝ³ → ℝ³` is tangent to `S²` if `x · X(x) = 0` for all `x ∈ S²`. -/
def IsTangentToSphere (X : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ sphere2, dot3 x (X x) = 0

/-- A smooth embedded surface `M ⊂ ℝ³` diffeomorphic to `S²` via `φ = ψ⁻¹`, together with a smooth
Gauss unit normal field `N = N̂ ∘ ψ` defined on an open neighborhood `U` of `S²`. -/
def IsEmbeddedSphereWithNormal (U : Set (Fin 3 → ℝ))
    (ψ N : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  IsOpen U ∧
  sphere2 ⊆ U ∧
  ContDiffOn ℝ ∞ ψ U ∧
  ContDiffOn ℝ ∞ N U ∧
  Set.InjOn ψ sphere2 ∧
  (∀ x ∈ sphere2, ∀ v : Fin 3 → ℝ, dot3 x v = 0 → fderiv ℝ ψ x v = 0 → v = 0) ∧
  (∀ x ∈ sphere2, dot3 (N x) (N x) = 1) ∧
  (∀ x ∈ sphere2, ∀ v : Fin 3 → ℝ, dot3 x v = 0 → dot3 (N x) (fderiv ℝ ψ x v) = 0)

/-- Affirmative answer to MathOverflow 224579: for any two smooth vector fields `X, Y` on `S²`
having the same singular points, there exists a smooth surface `M ⊂ ℝ³` diffeomorphic to `S²`
(parametrized by `ψ = φ⁻¹` with smooth Gauss unit normal `N`) such that `φ*(X)` is shape-related
to `φ*(Y)`, i.e. `dN_x(X(x)) = dψ_x(Y(x))` for all `x ∈ S²`. -/
theorem main :
    ∀ (X Y : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      ContDiff ℝ ∞ X →
      ContDiff ℝ ∞ Y →
      IsTangentToSphere X →
      IsTangentToSphere Y →
      (∀ x ∈ sphere2, X x = 0 ↔ Y x = 0) →
      ∃ (U : Set (Fin 3 → ℝ)) (ψ N : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
        IsEmbeddedSphereWithNormal U ψ N ∧
        ∀ x ∈ sphere2, fderiv ℝ N x (X x) = fderiv ℝ ψ x (Y x) := by
  sorry

end OMA.S_mo_224579
