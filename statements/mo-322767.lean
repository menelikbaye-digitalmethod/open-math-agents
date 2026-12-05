import Mathlib

/-! # Research-type questions in probability illustrating measure-theoretical techniques for students
Source: https://mathoverflow.net/questions/322767

One course problem answering the request: a detector raises independent false alarms
on successive trials, with probabilities decaying according to a power law. Is there
a last false alarm, or do false alarms persist arbitrarily late? The critical exponent
is one, including the harmonic boundary on the infinite-alarm side.
-/
namespace OMA.S_mo_322767
open MeasureTheory ProbabilityTheory Set

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (p : ℝ), 0 < p → (∀ n, MeasurableSet (A n)) → iIndepSet A P →
    (∀ n, P (A n) = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-p))) →
    P {ω | ∀ N : ℕ, ∃ n ≥ N, ω ∈ A n} = if p ≤ 1 then 1 else 0 := by sorry
end OMA.S_mo_322767
