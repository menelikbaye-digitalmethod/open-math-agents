import Mathlib

/-!
# Continuity of the discounted payoff of a scalar diffusion

MathOverflow question 240347, by avk255
https://mathoverflow.net/questions/240347

The drift, volatility and payoff are bounded, piecewise Lipschitz and locally
of bounded variation. Diffusion laws are expressed in weak form by the
martingale problem for the scalar generator μ f′ + σ² f″ / 2. The conjecture
asks whether the expected discounted payoff is continuous in the initial state
under the stated regularity hypotheses.
-/

open MeasureTheory Set
open scoped NNReal

namespace OMA.S_mo_240347

def Regular (f : ℝ → ℝ) : Prop :=
  (∃ lo hi, ∀ x, lo ≤ f x ∧ f x ≤ hi) ∧
  LocallyBoundedVariationOn f univ ∧
  ∃ (breaks : Finset ℝ) (L : ℝ≥0),
    ∀ a b : ℝ, Disjoint (Icc a b) (breaks : Set ℝ) → LipschitzOnWith L f (Icc a b)

abbrev Path := C(ℝ≥0, ℝ)

instance : MeasurableSpace Path := borel Path
instance : BorelSpace Path := ⟨rfl⟩

abbrev past (s : ℝ≥0) : MeasurableSpace Path :=
  ⨆ u : Iic s, MeasurableSpace.comap (fun ω : Path => ω u.1) (borel ℝ)

noncomputable def generator (μ σ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ x * deriv f x + (σ x) ^ 2 * deriv (deriv f) x / 2

def DiffusionLaw (μ σ : ℝ → ℝ) (x : ℝ) (P : Measure Path) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ ω ∂P, ω 0 = x) ∧
  ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
    ∀ (s t : ℝ≥0), s ≤ t →
    ∀ A : Set Path, @MeasurableSet Path (past s) A →
      (∫ ω in A, (f (ω t) - f (ω s)) -
        (∫ u in (s : ℝ)..(t : ℝ), generator μ σ f (ω u.toNNReal)) ∂P) = 0

noncomputable def value (P : ℝ → Measure Path) (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * f (ω t.toNNReal)) ∂P x

theorem main :
    ∀ (μ σ f : ℝ → ℝ) (P : ℝ → Measure Path) (r : ℝ),
      Regular μ → Regular σ → Regular f → (∀ x, DiffusionLaw μ σ x (P x)) →
      0 < r → Continuous (value P r f) := by
  sorry

end OMA.S_mo_240347
