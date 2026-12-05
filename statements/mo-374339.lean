import Mathlib

open MeasureTheory
namespace OMA.S_mo_374339

/-- Strict stationarity: every finite-dimensional law is invariant under time shifts. -/
def Strict {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (X : ℤ → Ω → E) : Prop :=
  ∀ (m : ℕ) (t : Fin m → ℤ) (h : ℤ),
    μ.map (fun ω i => X (t i + h) ω) = μ.map (fun ω i => X (t i) ω)

/-- Integration of order one, in the strict-stationarity convention. -/
def IOne {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℤ → Ω → ℝ) : Prop :=
  (∀ t, Measurable (X t)) ∧ ¬ Strict μ X ∧
    Strict μ (fun t ω => X (t + 1) ω - X t ω)

def Cointegrates {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℤ → Ω → ℝ) (a b : ℝ) : Prop :=
  Strict μ (fun t ω => a * X t ω + b * Y t ω)

/-- Title: Cointegration of (multiple) time series.
Source: https://mathoverflow.net/questions/374339

Nonzero cointegrating pairs are never unique. Fixing the second coefficient to
one gives existence, and joint stationarity of candidate normalized spreads is a
sufficient extra condition for uniqueness. For a finite family (including a
triplet), assume that individually stationary normalized spreads to series zero
are jointly stationary. Then pairwise cointegration implies the existence of a
stationary combination with every coefficient nonzero. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    (∀ (X Y : ℤ → Ω → ℝ), IOne μ X → IOne μ Y →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → Cointegrates μ X Y a b →
      (∃ a' b' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (a', b') ≠ (a, b) ∧
        Cointegrates μ X Y a' b') ∧
      (∃ q : ℝ, q ≠ 0 ∧ Cointegrates μ X Y q 1)) ∧
    (∀ (X Y : ℤ → Ω → ℝ), IOne μ X → IOne μ Y →
      ∀ a a' : ℝ,
      Strict μ (fun t ω => (a * X t ω + Y t ω, a' * X t ω + Y t ω)) → a = a') ∧
    (∀ (n : ℕ) (T : Fin (n + 2) → ℤ → Ω → ℝ),
      (∀ i, IOne μ (T i)) →
      (∀ i j, i ≠ j → ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Cointegrates μ (T i) (T j) a b) →
      (∀ r : Fin (n + 1) → ℝ,
        (∀ i, Strict μ (fun t ω => T i.succ t ω - r i * T 0 t ω)) →
        Strict μ (fun t ω i => T i.succ t ω - r i * T 0 t ω)) →
      ∃ c : Fin (n + 2) → ℝ, (∀ i, c i ≠ 0) ∧
        Strict μ (fun t ω => ∑ i, c i * T i t ω)) := by
  sorry

end OMA.S_mo_374339
