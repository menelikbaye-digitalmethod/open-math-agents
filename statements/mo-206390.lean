import Mathlib

/-!
# Multiplication on atomless L-infinity and the operator trace

Source: https://mathoverflow.net/questions/206390

On a second-countable metric space with a Borel measure vanishing on points,
a bounded real multiplier has distance at least its essential supremum from
every compact operator. Its multiplication operator is nuclear exactly when
the multiplier vanishes, so its usual nuclear trace is then zero. On a
finite measure space integration is a positive continuous tracial functional
on the commutative multiplication algebra itself.
-/

namespace OMA.S_mo_206390
open MeasureTheory
open scoped ENNReal
abbrev Linf {X:Type*} [MeasurableSpace X] (μ:Measure X) := Lp ℝ ∞ μ
noncomputable def mulOp {X:Type*} [MeasurableSpace X] (μ:Measure X) :
    Linf μ →L[ℝ] Linf μ →L[ℝ] Linf μ := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ ∞ ∞
def nuclear {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L:V→L[ℝ]V) : Prop :=
  ∃ (a:ℕ→V→L[ℝ]ℝ) (v:ℕ→V), Summable (fun n => ‖a n‖*‖v n‖) ∧
    HasSum (fun n => (a n).smulRight (v n)) L

theorem main : ∀ {X:Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (μ:Measure X) [NullSingletonClass μ],
    (∀ f:Linf μ, (∀ K:Linf μ→L[ℝ]Linf μ,IsCompactOperator K → ‖f‖≤‖mulOp μ f-K‖) ∧
      (IsCompactOperator (mulOp μ f) ↔ f=0) ∧ (nuclear (mulOp μ f) ↔ f=0)) ∧
    (∀ [IsFiniteMeasure μ], ∃ τ:Linf μ→L[ℝ]ℝ,
      (∀ f,τ f=∫ x,f x ∂μ) ∧ (∀ f:Linf μ,(∀ᵐ x ∂μ,0≤f x) → 0≤τ f) ∧
      ∀ f g,τ (mulOp μ f g)=τ (mulOp μ g f)) := by
  sorry

end OMA.S_mo_206390
