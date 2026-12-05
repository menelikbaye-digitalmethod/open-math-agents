import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Connectedness of the support of super-Brownian motion

Source: https://arxiv.org/abs/2409.11841, Perkins–Sénizergues,
Remark 1.11(a,b). The fixed-time law from a unit atom is characterized
by its usual log-Laplace equation, with Brownian generator Δ/2 and
positive quadratic branching rate. In dimension two, the assertion is
on survival at time one, not on the zero-mass event.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2409_11841

open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Brownian heat semigroup acting on bounded test functions. -/
def heat {d : ℕ} (t : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ z : Vec d, f (x + z) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 t.toNNReal)

def IsMildSolution {d : ℕ} (rate : ℝ) (f : Vec d →ᵇ ℝ)
    (u : ℝ → Vec d → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × Vec d => u p.1 p.2)
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
  (∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ u t x ∧ u t x ≤ C) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
    u t x = heat t f x -
      rate / 2 * ∫ s in Set.Icc (0 : ℝ) t, heat (t - s) (fun z => (u s z) ^ 2) x

/-- The law of X₁ from δ₀, using the unique bounded nonnegative mild solution. -/
def FixedTimeLaw {d : ℕ} (rate : ℝ) (P : Measure (FiniteMeasure (Vec d))) : Prop :=
  ∀ f : Vec d →ᵇ ℝ, (∀ x, 0 ≤ f x) →
    ∃ u : ℝ → Vec d → ℝ, IsMildSolution rate f u ∧
      (∫ m : FiniteMeasure (Vec d), Real.exp (-(∫ x, f x ∂m.toMeasure)) ∂P) =
        Real.exp (-u 1 0)

theorem main :
    (∀ (rate : ℝ) (P : Measure (FiniteMeasure (Vec 3))) [IsProbabilityMeasure P],
      0 < rate → FixedTimeLaw rate P →
        ∀ᵐ m ∂P, IsTotallyDisconnected m.toMeasure.support) ∧
    (∀ (rate : ℝ) (P : Measure (FiniteMeasure (Vec 2))) [IsProbabilityMeasure P],
      0 < rate → FixedTimeLaw rate P →
        ∀ᵐ m ∂P, m.toMeasure ≠ 0 → ¬ IsTotallyDisconnected m.toMeasure.support) := by
  sorry

end

end OMA.S_arxiv_2409_11841
