import Mathlib

/-!
# A weighted ergodic average

Source: https://mathoverflow.net/questions/231517
Credit: @jaredwilder

READING CHOICES:
- An irrational rotation of the unit circle is represented on real lifts by x ↦ x + α,
  with α irrational and observables one-periodic.
- The invariant distribution is Lebesgue measure on the half-open unit interval [0, 1).
- The independent fair Bernoulli bits are modeled as the infinite product of the
  uniform probability distribution on Bool.
- K_i is the integer encoded by the first i bits, including K_0 = 0.
- The random weights a_(N,k) average f(x + K_i α) over i = 0,...,N-1.
- All real-valued integrable periodic f are quantified, as asked.
- Almost sure convergence is quantified over the random bit path and then the
  initial point of the irrational rotation.
- The natural N = 0 case is assigned average 0; it does not affect convergence.
-/

namespace OMA.S_mo_231517

open MeasureTheory Filter
open scoped ENNReal

noncomputable def coinLaw : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set Bool))

def bitPrefix (ε : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if ε k then 2 ^ k else 0

noncomputable def weightedAverage (α : ℝ) (f : ℝ → ℝ)
    (ε : ℕ → Bool) (x : ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, f (x + (bitPrefix ε i : ℝ) * α)) / N

def OnePeriodic (f : ℝ → ℝ) : Prop := ∀ x : ℝ, f (x + 1) = f x

theorem main :
    ∀ α : ℝ, Irrational α →
      ∀ f : ℝ → ℝ, OnePeriodic f → IntegrableOn f (Set.Ico (0 : ℝ) 1) →
        ∀ᵐ ε ∂coinLaw, ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
          Tendsto (weightedAverage α f ε x) atTop
            (nhds (∫ y in Set.Ico (0 : ℝ) 1, f y ∂volume)) := by
  sorry

end OMA.S_mo_231517
