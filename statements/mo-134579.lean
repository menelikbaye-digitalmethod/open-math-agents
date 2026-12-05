import Mathlib
/-! # Sensitivity of exponential map to the continuous perturbations of smooth metrics
https://mathoverflow.net/questions/134579

We test continuity on the plane with metrics `dx² + a(x)² dy²`.
The bounds below make these metrics bi-Lipschitz to Euclidean space, hence complete.
The two equations are the affinely parametrized geodesic equations (the second
in conserved-momentum form). At time t the geodesic gives exp₀(t v) for v=(0,1).
-/
namespace OMA.S_mo_134579
open scoped ContDiff

def regular (a : ℝ → ℝ) : Prop := ContDiff ℝ ∞ a ∧ ∀ x, 1 ≤ a x ∧ a x ≤ 5

def ray (a X Y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 X ∧ ContDiff ℝ 2 Y ∧ X 0 = 0 ∧ Y 0 = 0 ∧ deriv X 0 = 0 ∧ deriv Y 0 = 1 ∧
  (∀ t, deriv (deriv X) t = a (X t) * deriv a (X t) * (deriv Y t)^2) ∧
  (∀ t, a (X t)^2 * deriv Y t = a 0 ^2)

theorem main : ∀ (a : ℝ → ℝ) (b X Y : ℕ → ℝ → ℝ), regular a → (∀ n, regular (b n)) →
  TendstoUniformly (fun n x => (b n x)^2) (fun x => (a x)^2) Filter.atTop →
  (∀ n, ray (b n) (X n) (Y n)) → ∃ U V, ray a U V ∧ ∀ t,
  Filter.Tendsto (fun n => X n t) Filter.atTop (nhds (U t)) ∧
  Filter.Tendsto (fun n => Y n t) Filter.atTop (nhds (V t)) := by sorry
end OMA.S_mo_134579
