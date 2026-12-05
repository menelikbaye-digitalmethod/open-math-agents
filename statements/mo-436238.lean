import Mathlib
/-! # Morse theory for compact sets bounded by hypersurfaces in euclidian space
https://mathoverflow.net/questions/436238 -/
namespace OMA.S_mo_436238
open Set
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Hessian evaluated on two directions by mixed differentiation. -/
noncomputable def Hess (f : E → ℝ) (x v w : E) : ℝ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => f (x + t • v + s • w)) 0) 0

def Morse (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ x, fderiv ℝ f x = 0 →
  ∀ v, (∀ w, Hess f x v w = 0) → v = 0

/-- The boundary is locally a regular level hypersurface. -/
def SmoothBoundary (X : Set E) : Prop := ∀ x ∈ frontier X, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
  ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ fderiv ℝ g x ≠ 0 ∧ ∀ y ∈ U, (y ∈ frontier X ↔ g y = 0)

/-- A regular local defining function whose conormal spans the differential of f. -/
def BoundaryCritical (X : Set E) (f : E → ℝ) (x : E) : Prop := x ∈ frontier X ∧
  ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ fderiv ℝ g x ≠ 0 ∧
  (∀ y ∈ U, (y ∈ frontier X ↔ g y = 0)) ∧ ∃ c : ℝ, fderiv ℝ f x = c • fderiv ℝ g x

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  (X : Set E) (f : E → ℝ), IsCompact X → SmoothBoundary X → Morse f → ∀ a b : ℝ, a < b →
  (∀ x, BoundaryCritical X f x → f x ∉ Icc a b) →
  Nonempty (ContinuousMap.HomotopyEquiv {x : E // x ∈ X ∧ f x ≤ a} {x : E // x ∈ X ∧ f x ≤ b}) := by sorry
end OMA.S_mo_436238
