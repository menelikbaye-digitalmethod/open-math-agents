import Mathlib

/-! # On a generator of a continuous-time Markov chain
https://mathoverflow.net/questions/451059

Transition expectations are described by the first-jump renewal equation: conditional on the first jump time s and destination y the remaining expectation is u (t-s) y. The holding-time density is r x * exp (-r x*s), and q x is the post-jump law. -/
namespace OMA.S_mo_451059
open Filter MeasureTheory
open scoped Topology

theorem main : ∀ {S : Type*} [Countable S] [Nonempty S]
    (r : S → ℝ) (M : ℝ) (hr : ∀ x, 0 < r x ∧ r x ≤ M)
    (q : S → S → ℝ) (hq : ∀ x y, 0 ≤ q x y) (hq1 : ∀ x, HasSum (q x) 1)
    (hdiag : ∀ x, q x x = 0)
    (f : S → ℝ) (B : ℝ) (hf : ∀ x, |f x| ≤ B)
    (u : ℝ → S → ℝ) (hu : ∀ t ≥ 0, ∀ x, |u t x| ≤ B)
    (hi : ∀ t ≥ 0, ∀ x, IntervalIntegrable (fun s => r x * Real.exp (-r x*s) * ∑' y, q x y * u (t-s) y) volume 0 t)
    (hjump : ∀ t ≥ 0, ∀ x, u t x = Real.exp (-r x*t) * f x + ∫ s in (0:ℝ)..t, r x * Real.exp (-r x*s) * ∑' y, q x y * u (t-s) y) ,
    (∀ x, Tendsto (fun t => (u t x - f x)/t) (𝓝[>] 0) (𝓝 (r x * ∑' y, q x y * (f y - f x)))) ∧
    (∀ t > 0, ∀ x, |(u t x - f x)/t| ≤ 2*B*M) := by sorry
end OMA.S_mo_451059
