import Mathlib

/-!
# Uniqueness of a stopped diffusion with survival-dependent noise

Source: https://mathoverflow.net/questions/421291
Credit: @laurilehtinen

For a fixed candidate survival function the diffusion coefficient is deterministic.
Its stochastic integral has the path law of Brownian motion at the integrated
variance clock, independently of the initial value. Equality of the survival
functions fixes the original stochastic integrand on a common driving noise.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_421291

noncomputable section

def clock (b : ℝ → ℝ) (m : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  (∫ s in (0 : ℝ)..(t : ℝ),
    ((1 + if 0 < b s then m s.toNNReal else 0) ^ 2)⁻¹).toNNReal

def position {Ω : Type*} (b : ℝ → ℝ) (m : ℝ≥0 → ℝ) (x : Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x ω + (∫ s in (0 : ℝ)..(t : ℝ), b s) + W (clock b m t) ω

def alive {Ω : Type*} (b : ℝ → ℝ) (m : ℝ≥0 → ℝ) (x : Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | ∀ s : ℝ≥0, s ≤ t → 0 < position b m x W s ω}

def IsSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b : ℝ → ℝ) (m : ℝ≥0 → ℝ) (x : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  Measurable m ∧ (∀ t, m t ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t, m t = (P (alive b m x W t)).toReal

def stopped {Ω : Type*} (b : ℝ → ℝ) (m : ℝ≥0 → ℝ) (x : Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (alive b m x W t).indicator (position b m x W t) ω

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (x : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (b : ℝ → ℝ) (m₁ m₂ : ℝ≥0 → ℝ),
      MemLp x 2 P → (∀ᵐ ω ∂P, 0 < x ω) → IsBrownianReal W P →
      IndepFun x (fun ω t => W t ω) P → Measurable b →
      (∃ B : ℝ, ∀ t, 0 ≤ t → |b t| ≤ B) →
      IsSurvival P b m₁ x W → IsSurvival P b m₂ x W →
      m₁ = m₂ ∧ ∀ᵐ ω ∂P, ∀ t, stopped b m₁ x W t ω = stopped b m₂ x W t ω := by
  sorry

end

end OMA.S_mo_421291
