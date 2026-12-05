import Mathlib
/-! # How to apply Newton polygon to discuss about the roots of a multi-variate p-adic power series?
https://mathoverflow.net/questions/371661

Use the lower faces of the convex hull of the lifted support. Heights here use the positively rescaled valuation `-log ‖·‖`. The functional exposing a lower face adds the dot product of the exponent with the weight vector to its height.
-/
namespace OMA.S_mo_371661
noncomputable section
abbrev Index (n : ℕ) := Fin n → ℕ
def height {K : Type*} [NormedField K] (z : K) : ℝ := -Real.log ‖z‖
def liftPt {K : Type*} [NormedField K] {n : ℕ} (a : Index n → K) (i : Index n) : (Fin n → ℝ) × ℝ := (fun j => (i j : ℝ), height (a i))
def newtonHull {K : Type*} [NormedField K] {n : ℕ} (a : Index n → K) := convexHull ℝ (liftPt a '' {i | a i ≠ 0})
def level {n : ℕ} (w : Fin n → ℝ) (q : (Fin n → ℝ) × ℝ) := q.2 + ∑ j, q.1 j * w j
/-- At a convergent torus zero, the exposing functional is minimized on at least two distinct lifted exponents. This holds over any ultrametric normed field, in particular p-adic fields. -/
theorem main : ∀ {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}, 0 < n → ∀ (a : Index n → K) (x : Fin n → K), (∃ i, a i ≠ 0) → (∀ j, x j ≠ 0) → HasSum (fun i => a i * ∏ j, x j ^ i j) 0 → ∃ i k, i ≠ k ∧ a i ≠ 0 ∧ a k ≠ 0 ∧ level (height ∘ x) (liftPt a i) = level (height ∘ x) (liftPt a k) ∧ ∀ t, a t ≠ 0 → level (height ∘ x) (liftPt a t) ≥ level (height ∘ x) (liftPt a i) := by sorry
end
end OMA.S_mo_371661
