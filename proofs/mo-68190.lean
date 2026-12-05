import OMAStatements.S_mo_68190
import Mathlib

/-!
Proof of mo-68190. With `g = μ[1_A | m]`, which is `m`-measurable, the pull-out property gives
`μ[g · 1_E | m] = g · μ[1_E | m]`, and integrating (the integral of a conditional expectation is
the integral of the function) yields `∫ 1_E g = ∫ μ[1_E | m] μ[1_A | m]`. This expression is
symmetric in `A` and `E`, which gives the second identity.
Credit: @yhay81
-/

open MeasureTheory OMA.S_mo_68190

private theorem key {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀) (A E : Set Ω) (hE : MeasurableSet[m₀] E) :
    (∫ x, eventIndicator E x * (μ[eventIndicator A | m]) x ∂μ) =
      ∫ x, (μ[eventIndicator E | m]) x * (μ[eventIndicator A | m]) x ∂μ := by
  set g := μ[eventIndicator A | m]
  have hgi : Integrable g μ := integrable_condExp
  have hEi : Integrable (eventIndicator E) μ := by
    unfold eventIndicator
    exact (integrable_const (1 : ℝ)).indicator hE
  have hprod : Integrable (g * eventIndicator E) μ := by
    have : g * eventIndicator E = E.indicator g := by
      funext x
      by_cases hx : x ∈ E <;> simp [eventIndicator, hx]
    rw [this]
    exact hgi.indicator hE
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := m) stronglyMeasurable_condExp hprod hEi
  calc (∫ x, eventIndicator E x * g x ∂μ) = ∫ x, (g * eventIndicator E) x ∂μ := by
        congr 1; funext x; simp [mul_comm]
    _ = ∫ x, (μ[g * eventIndicator E | m]) x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, (g * μ[eventIndicator E | m]) x ∂μ := integral_congr_ae hpull
    _ = _ := by congr 1; funext x; simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_68190.main := by
  intro Ω m₀ μ _ m hm A E hA hE
  have k1 := @key Ω m₀ μ _ m hm A E hE
  have k2 := @key Ω m₀ μ _ m hm E A hA
  refine ⟨k1, ?_⟩
  rw [k1, k2]
  congr 1; funext x; ring
