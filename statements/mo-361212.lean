import Mathlib
/-! # Lorentzian manifolds of negative spacelike sectional curvature
Source: https://mathoverflow.net/questions/361212

The no-conjugate-points assertion restricted to simply connected Lorentzian
surfaces with global metric `-dt² + f(t)² dx²`. Refuting this restriction
refutes the asserted absence of conjugate points or cut points. -/
namespace OMA.S_mo_361212

def normSq (f : ℝ → ℝ) (t : ℝ) (v : ℝ × ℝ) : ℝ :=
  -v.1 ^ 2 + f t ^ 2 * v.2 ^ 2

/-- A two-plane in a surface is the whole tangent space. -/
def NonpositiveSpacelike (f : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (P : Submodule ℝ (ℝ × ℝ)), P = ⊤ →
    (∀ v ∈ P, v ≠ 0 → 0 < normSq f t v) → deriv (deriv f) t / f t ≤ 0

/-- The affine geodesic equation and positive tangent squared norm. -/
def SpacelikeGeodesic (f t x : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 t ∧ ContDiff ℝ 2 x ∧ ∀ s : ℝ,
    0 < normSq f (t s) (deriv t s, deriv x s) ∧
    deriv (deriv t) s + f (t s) * deriv f (t s) * (deriv x s)^2 = 0 ∧
    deriv (deriv x) s + 2 * (deriv f (t s) / f (t s)) * deriv t s * deriv x s = 0

/-- Coordinate Jacobi equation: the linearization of the affine geodesic
equation, with field components `A,B`. -/
def Jacobi (f t x A B : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧ ∀ s : ℝ,
    deriv (deriv A) s +
      ((deriv f (t s))^2 + f (t s) * deriv (deriv f) (t s)) * A s * (deriv x s)^2 +
      2 * f (t s) * deriv f (t s) * deriv x s * deriv B s = 0 ∧
    deriv (deriv B) s +
      2 * ((deriv (deriv f) (t s) * f (t s) - (deriv f (t s))^2) / (f (t s))^2) *
        A s * deriv t s * deriv x s +
      2 * (deriv f (t s) / f (t s)) * (deriv A s * deriv x s + deriv t s * deriv B s) = 0

/-- Absence of conjugate points in the global warped-coordinate subclass. -/
theorem main :
    ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → (∀ t, 0 < f t) →
    SimplyConnectedSpace (ℝ × ℝ) → NonpositiveSpacelike f →
    ∀ t x : ℝ → ℝ, SpacelikeGeodesic f t x →
    ∀ a b : ℝ, a < b → ¬ ∃ A B : ℝ → ℝ, Jacobi f t x A B ∧
      (A a, B a) = 0 ∧ (A b, B b) = 0 ∧
      ∃ s ∈ Set.Ioo a b, (A s, B s) ≠ 0 := by
  sorry
end OMA.S_mo_361212
