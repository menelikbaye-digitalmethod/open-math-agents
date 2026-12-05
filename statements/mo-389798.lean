import Mathlib
/-! # Condition under which the Clarke's subdifferential is locally Lipschitzian
https://mathoverflow.net/questions/389798 -/
namespace OMA.S_mo_389798
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Finite Boolean combinations of analytic sign conditions on a neighborhood. -/
inductive Signs (U : Set (E × ℝ)) : Set (E × ℝ) → Prop
| pos (p : E × ℝ → ℝ) (h : AnalyticOnNhd ℝ p U) : Signs U {q | 0 < p q}
| negation {s} : Signs U s → Signs U sᶜ
| conj {s t} : Signs U s → Signs U t → Signs U (s ∩ t)
def SemiAnalytic (f : E → ℝ) := ∀ a : E × ℝ, ∃ U ∈ 𝓝 a, ∃ s, Signs U s ∧ ∀ q ∈ U, (q.2 = f q.1 ↔ q ∈ s)
/-- Use the differential covector (isometric to the Euclidean gradient). -/
def clarke (f : E → ℝ) (x : E) := closure (convexHull ℝ {g | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ i, DifferentiableAt ℝ f (u i)) ∧ Tendsto (fun i => fderiv ℝ f (u i)) atTop (𝓝 g)})
/-- Use distinct points for the strict estimate, to exclude the spurious diagonal obstruction. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (f : E → ℝ), LocallyLipschitz f → SemiAnalytic f → IsClosed {x | f x ≤ 0} → AnalyticOnNhd ℝ f {x | f x ≤ 0}ᶜ → AnalyticOnNhd ℝ f (interior {x | f x ≤ 0}) → ∀ K : Set E, Convex ℝ K → IsCompact K → ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∃ δ > 0, ∀ y ∈ Metric.ball x δ ∩ K, ∀ z ∈ Metric.ball x δ ∩ K, y ≠ z → sInf {r | ∃ g ∈ clarke f y, ∃ h ∈ clarke f z, r = ‖g-h‖} < L * ‖y-z‖ := by sorry
end OMA.S_mo_389798
