import Mathlib

/-!
# When a random measure admits a stick-breaking representation

Source: https://mathoverflow.net/questions/295237
Credit: @romechenko

The atom locations and break fractions may depend on one another.
With this convention, a random probability measure on a nonempty
standard Borel space admits such a representation exactly when it
is almost surely concentrated on a countable set. The remaining
stick has mass tending to zero. For i.i.d. locations sampled from an
atomless base law independently of the weights, the extra condition
is a moment identity indexed by the equality patterns of finite samples.
-/

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace OMA.S_mo_295237

def PurelyAtomic {E : Type*} [MeasurableSpace E] (ν : Measure E) : Prop :=
  ∃ s : Set E, s.Countable ∧ ν sᶜ = 0

noncomputable def remaining (breaks : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range n, (1 - breaks j)

noncomputable def fromBreaks {E : Type*} [MeasurableSpace E]
    (breaks : ℕ → ℝ≥0∞) (atom : ℕ → E) : Measure E :=
  Measure.sum fun n => (breaks n * remaining breaks n) • Measure.dirac (atom n)

noncomputable def firstIndex {E : Type*} {n : ℕ} (x : Fin n → E) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter fun j => x j = x i).min' ⟨i, by simp⟩

noncomputable def iidSamples {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (n : ℕ) : Measure (Fin n → E) :=
  Measure.pi (fun _ => ν)

noncomputable def fromWeights {E : Type*} [MeasurableSpace E]
    (w : ℕ → ℝ≥0∞) (x : ℕ → E) : Measure E :=
  Measure.sum fun j => w j • Measure.dirac (x j)

def HasIndependentLocations {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (M : Ω → Measure E) (H : Measure E) : Prop :=
  ∃ W : Measure (ℕ → ℝ≥0∞), W Set.univ = 1 ∧ W {w | (∑' j, w j) = 1} = 1 ∧
    P.map M = (W.prod (Measure.infinitePi fun _ : ℕ => H)).map
      (fun wx => fromWeights wx.1 wx.2)

def EqualityPatternMoments {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (M : Ω → Measure E) (H : Measure E) : Prop :=
  ∀ n : ℕ, ∀ S : Set (Fin n → E), MeasurableSet S →
    (∫⁻ ω, (iidSamples (M ω) n) S ∂P) =
      ∑ r : Fin n → Fin n,
        (∫⁻ ω, (iidSamples (M ω) n) {x | firstIndex x = r} ∂P) *
          ((iidSamples H n).map (fun x i => x (r i))) S

theorem main :
    ∀ (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E]
      [StandardBorelSpace E] [Nonempty E]
      (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → Measure E),
      Measurable M → (∀ ω, M ω Set.univ = 1) →
      (((∀ᵐ ω ∂P, PurelyAtomic (M ω)) ↔
        ∃ (breaks : ℕ → Ω → ℝ≥0∞) (atom : ℕ → Ω → E),
          (∀ n, Measurable (breaks n) ∧ Measurable (atom n)) ∧
          ∀ᵐ ω ∂P,
            (∀ n, breaks n ω ≤ 1) ∧
            Tendsto (remaining (fun n => breaks n ω)) atTop (𝓝 0) ∧
            M ω = fromBreaks (fun n => breaks n ω) (fun n => atom n ω)) ∧
      (∀ (H : Measure E) [IsProbabilityMeasure H], (∀ x, H {x} = 0) →
        (HasIndependentLocations P M H ↔
          (∀ᵐ ω ∂P, PurelyAtomic (M ω)) ∧ EqualityPatternMoments P M H))) := by
  sorry

end OMA.S_mo_295237
