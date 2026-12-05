import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_331175

/-- The time of arrival number `n` is the sum of the first `n` interarrival times. -/
def arrivalTime {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, X k ω

/-- The first arrival at or after `t` has number `arrivalIndex X t ω + 1`.
This gives the last index strictly before `t` on positive, unbounded paths for `t > 0).
The index is zero at time zero on those paths and defaults to zero if no arrival reaches `t`. -/
noncomputable def arrivalIndex {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ n, t ≤ arrivalTime X (n + 1) ω then Nat.find h else 0

/-- The age at `t` is the time since the last arrival or the origin. -/
noncomputable def age {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  t - arrivalTime X (arrivalIndex X t ω) ω

/-- The residual time at `t` is the time to the next arrival. -/
noncomputable def residual {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  arrivalTime X (arrivalIndex X t ω + 1) ω - t

/-- In MathOverflow 331175, independent exponential interarrival times define an
unbounded renewal process. At each nonnegative time its age and residual time are
independent. The residual time has the interarrival law, and the age has the law
of the first interarrival time capped at the observation time. The interarrival
sequence starts at index zero. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (a : ℝ) (X : ℕ → Ω → ℝ) (t : ℝ),
      0 < a → 0 ≤ t → (∀ n, Measurable (X n)) → iIndepFun X μ →
      (∀ n, μ.map (X n) = expMeasure a) →
      (∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) →
      IndepFun (age X t) (residual X t) μ ∧
        μ.map (residual X t) = expMeasure a ∧
        μ.map (age X t) = μ.map (fun ω ↦ min (X 0 ω) t) := by
  sorry

end OMA.S_mo_331175
