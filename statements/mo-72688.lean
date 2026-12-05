import Mathlib
/-! # Estimating moments of diffusion processes
https://mathoverflow.net/questions/72688 -/
namespace OMA.S_mo_72688
open MeasureTheory Set
noncomputable def gen (a b f : ℝ → ℝ) (x : ℝ) : ℝ := a x * deriv f x + (b x)^2 / 2 * deriv (deriv f) x
noncomputable def mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ w, f (X t w) ∂P
/-- Integrability for taking expectations in the integrated martingale problem. -/
def finiteTest {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (a b f : ℝ → ℝ) (T : ℝ) := ∀ t ∈ Icc 0 T, Integrable (fun w => f (X t w)) P ∧ Integrable (fun w => gen a b f (X t w)) P ∧ IntervalIntegrable (fun r => ∫ w, |gen a b f (X r w)| ∂P) volume 0 t ∧ IntervalIntegrable (mean P X (gen a b f)) volume 0 t
/-- Continuous adapted process solving the weak generator equation conditional on past events.
The extended test class stipulates true, rather than merely local, martingale identities. -/
structure Diffusion {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) (a b : ℝ → ℝ) (T : ℝ) : Prop where
  paths : ∀ᵐ w ∂P, ContinuousOn (fun t => X t w) (Icc 0 T)
  law : ∃ F : ℝ → MeasurableSpace Ω, Monotone F ∧ (∀ t, F t ≤ m) ∧ (∀ t, Measurable[F t] (X t)) ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → finiteTest P X a b f T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, ∀ A : Set Ω, MeasurableSet[F s] A →
    (∫ w in A, f (X t w) ∂P) = (∫ w in A, f (X s w) ∂P) + ∫ r in s..t, ∫ w in A, gen a b f (X r w) ∂P
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → ℝ) (a b : ℝ → ℝ) (k : ℕ) (T M : ℝ), 0 < k → 0 < T → Diffusion P X a b T →
  let f := fun x : ℝ => x^k
  ContDiff ℝ 2 (gen a b f) → finiteTest P X a b f T → finiteTest P X a b (gen a b f) T →
  (∀ s ∈ Icc 0 T, |mean P X (gen a b (gen a b f)) s| ≤ M) →
  |mean P X f T - (mean P X f 0 + T * mean P X (gen a b f) 0)| ≤ M * T^2 / 2 := by sorry
end OMA.S_mo_72688
