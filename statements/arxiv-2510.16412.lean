import Mathlib

/-!
# Improving a Young function while almost keeping the Orlicz integral

Source: https://arxiv.org/abs/2510.16412, Lemma 1.4 (Vincent Guedj and Ahmed Zeriahi,
High energy plurisubharmonic classes)

A Young function (Definition 1.1 of the paper) is a convex increasing function
h : [0, +∞) → [0, +∞) with h(0) = 0 and h(s)/s → +∞ as s → +∞. Lemma 1.4: let f ≥ 0 be
measurable and let h be a Young function with ∫ h ∘ f dμ < +∞. Then for every κ > 1 there is
a Young function ĥ with ĥ(t)/h(t) → +∞ and ∫ ĥ ∘ f dμ ≤ κ ∫ h ∘ f dμ.

Modelling notes.
* The paper works with a positive Borel measure μ on a domain Ω ⊂ ℂⁿ, but the proof of
  Lemma 1.4 uses nothing about Ω or μ. Here (α, μ) is an arbitrary measure space, which
  contains the paper's setting as a special case.
* Functions on [0, +∞) are modelled as real functions on ℝ, with convexity and monotonicity
  required on Set.Ici 0 only; values outside [0, +∞) are irrelevant. Nonnegativity of a Young
  function follows from monotonicity and h(0) = 0.
* The integrals of the nonnegative functions h ∘ f and ĥ ∘ f are lower Lebesgue integrals
  (values in [0, +∞]), so the conclusion includes that ĥ ∘ f has finite integral.
-/

namespace OMA.S_arxiv_2510_16412

open MeasureTheory Filter Topology

/-- Young function in the sense of Definition 1.1 of the paper: convex and increasing on
[0, +∞), vanishing at 0, with h(s)/s → +∞. -/
def IsYoung (h : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) h ∧ MonotoneOn h (Set.Ici 0) ∧ h 0 = 0 ∧
    Tendsto (fun s => h s / s) atTop atTop

theorem main : ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ),
    Measurable f → (∀ x, 0 ≤ f x) → ∀ h : ℝ → ℝ, IsYoung h →
    ∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ < ⊤ → ∀ κ : ℝ, 1 < κ →
    ∃ h' : ℝ → ℝ, IsYoung h' ∧ Tendsto (fun t => h' t / h t) atTop atTop ∧
      ∫⁻ x, ENNReal.ofReal (h' (f x)) ∂μ ≤ ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ := by
  sorry

end OMA.S_arxiv_2510_16412
