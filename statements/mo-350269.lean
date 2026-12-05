import Mathlib
/-! # Some properties of fractional Dirichlet heat kernel
Source: https://mathoverflow.net/questions/350269

The deduction from the parabolic maximum principle uses the symmetrized
singular integral on the full space (on zero extensions in the Dirichlet case).
`free` is the real Fourier integral; the omitted sine term is odd. -/
namespace OMA.S_mo_350269
open MeasureTheory Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def free {n : ℕ} (s : ℝ) (x y : E n) (t : ℝ) :=
 ((2 * Real.pi)^n)⁻¹ * ∫ ξ : E n, Real.exp (-t * ‖ξ‖ ^ (2*s)) * Real.cos (inner ℝ ξ (x-y))
noncomputable def integrand {n : ℕ} (s : ℝ) (f : E n → ℝ) (x z : E n) :=
 (2*f x - f (x+z) - f (x-z)) / ‖z‖ ^ ((n:ℝ)+2*s)
def Heat {n : ℕ} (s c : ℝ) (D : Set (E n)) (u : E n → ℝ → ℝ) :=
 ∀ x ∈ D, ∀ t > 0, Integrable (integrand s (fun z => u z t) x) ∧
 HasDerivAt (u x) (-c * ∫ z, integrand s (fun y => u y t) x z) t
def Regular {n : ℕ} (u : E n → ℝ → ℝ) := Continuous (fun p : E n × Ici (0:ℝ) => u p.1 p.2) ∧
 ∀ T > 0, ∃ M : ℝ, ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ M
def Comparison {n : ℕ} (s c : ℝ) (D : Set (E n)) := ∀ u v, Regular u → Regular v →
 Heat s c D u → Heat s c D v → (∀ x, u x 0 ≤ v x 0) →
 (∀ x ∉ D, ∀ t > 0, u x t ≤ v x t) → ∀ x ∈ D, ∀ t > 0, u x t ≤ v x t
def Test {n : ℕ} (D : Set (E n)) (f : E n → ℝ) := Continuous f ∧ (∀ x, 0 ≤ f x) ∧
 ∃ K : Set (E n), IsCompact K ∧ K ⊆ D ∧ ∀ x ∉ K, f x = 0

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (D : Set (E n)), IsOpen D → Bornology.IsBounded D →
 ∀ s c : ℝ, 0 < s → s < 1 → 0 < c → Comparison s c D → Comparison (n:=n) s c univ →
 ∀ k : E n → E n → ℝ → ℝ,
 (∀ x ∈ D, ∀ t > 0, ContinuousOn (fun y => k x y t) D ∧ ContinuousOn (fun y => free s x y t) D) →
 (∀ f, Test D f → ∃ u v, Regular u ∧ Regular v ∧ Heat s c D u ∧ Heat (n:=n) s c univ v ∧
 (∀ x, u x 0 = f x ∧ v x 0 = f x) ∧ (∀ x ∉ D, ∀ t > 0, u x t = 0) ∧
 (∀ x ∈ D, ∀ t > 0, IntegrableOn (fun y => k x y t * f y) D ∧
 IntegrableOn (fun y => free s x y t * f y) D ∧ u x t = ∫ y in D, k x y t * f y) ∧
 (∀ x ∈ D, ∀ t > 0, v x t = ∫ y in D, free s x y t * f y)) →
 ∀ x ∈ D, ∀ y ∈ D, ∀ t > 0, 0 ≤ k x y t ∧ k x y t ≤ free s x y t := by sorry
end OMA.S_mo_350269
