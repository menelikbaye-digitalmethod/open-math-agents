import Mathlib

/-!
Source: https://mathoverflow.net/questions/309897

A stonean space is a compact Hausdorff extremally disconnected space; it is hyperstonean when
every nonzero positive `f ∈ C(X, ℝ)` is seen by a positive normal functional (a positive linear
functional on `C(X, ℝ)` preserving suprema of bounded increasing nets, the supremum taken in the
lattice `C(X, ℝ)`; such a net is encoded by its range, a nonempty directed set). A self-adjoint
function is given by a closed nowhere dense set `Z` and `f : X → ℝ` (values on `Z` are ignored),
continuous on `X \ Z`, with `|f q| → ∞` as `q → p` inside `X \ Z` for every `p ∈ Z`. The question
asks that `f + g` and `f * g`, defined on `X \ (Z_f ∪ Z_g)`, extend to a self-adjoint function,
uniquely: any two such extensions have the same exceptional set and agree outside it.
-/

open Filter Topology

namespace OMA.S_mo_309897

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A positive normal functional on `C(X, ℝ)`. -/
def IsPositiveNormal (μ : C(X, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ μ f) ∧
    ∀ S : Set C(X, ℝ), S.Nonempty → DirectedOn (· ≤ ·) S → BddAbove S →
      ∀ f : C(X, ℝ), IsLUB S f → IsLUB (μ '' S) (μ f)

/-- A stonean space `X` is hyperstonean if positive normal functionals separate positive
elements of `C(X, ℝ)` from zero. -/
def IsHyperstonean (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : C(X, ℝ), 0 ≤ f → f ≠ 0 → ∃ μ : C(X, ℝ) →ₗ[ℝ] ℝ, IsPositiveNormal μ ∧ μ f ≠ 0

/-- `f` is a self-adjoint function on `X` with exceptional set `Z`. -/
def IsSelfAdjointFn (Z : Set X) (f : X → ℝ) : Prop :=
  IsClosed Z ∧ interior Z = ∅ ∧ ContinuousOn f Zᶜ ∧
    ∀ p ∈ Z, Tendsto (fun q => |f q|) (𝓝[Zᶜ] p) atTop

/-- The self-adjoint function `(Z, h)` extends `φ`, given on the complement of `W`. -/
def ExtendsOn (W : Set X) (φ : X → ℝ) (Z : Set X) (h : X → ℝ) : Prop :=
  IsSelfAdjointFn Z h ∧ Z ⊆ W ∧ ∀ x ∉ W, h x = φ x

/-- `φ`, given on the complement of `W`, extends to a unique self-adjoint function. -/
def HasUniqueExtension (W : Set X) (φ : X → ℝ) : Prop :=
  ∃ Z h, ExtendsOn W φ Z h ∧
    ∀ Z' h', ExtendsOn W φ Z' h' → Z' = Z ∧ ∀ x ∉ Z, h' x = h x

theorem main : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ExtremallyDisconnected X], IsHyperstonean X →
    ∀ (Zf Zg : Set X) (f g : X → ℝ), IsSelfAdjointFn Zf f → IsSelfAdjointFn Zg g →
    HasUniqueExtension (Zf ∪ Zg) (fun x => f x + g x) ∧
      HasUniqueExtension (Zf ∪ Zg) (fun x => f x * g x) := by sorry

end OMA.S_mo_309897
