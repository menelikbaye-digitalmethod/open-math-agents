import Mathlib
/-! # A combinatorial gadget for smoothly slice knots
https://mathoverflow.net/questions/315059

A rational polynomial symmetric-double certificate. Use the upper half-space model
of the four-ball minus a boundary point. The knot is parametrized on the unit circle.
The certificate tests on the polynomials are first-order real closed field tests.
-/
namespace OMA.S_mo_315059
abbrev V := ℝ × ℝ
abbrev W := (ℝ × ℝ) × (ℝ × ℝ)
def disk : Set V := {u | u.1^2 + u.2^2 ≤ 1}
def circle : Set V := {u | u.1^2 + u.2^2 = 1}
noncomputable def ev (p : Polynomial ℚ) (x : ℝ) := (p.map (algebraMap ℚ ℝ)).eval x
noncomputable def certificate (p q s : Polynomial ℚ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < ev s x) ∧
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, ev p.derivative x ≠ 0 ∨ ev q.derivative x ≠ 0) ∧
  Set.InjOn (fun x => ((ev p x, ev q x), (1-x^2)*(ev s x)^2)) (Set.Icc (-1 : ℝ) 1)
/-- A smooth embedded disk in the upper half-space, meeting its boundary neatly.
Injectivity on the compact disk gives the topological embedding. -/
noncomputable def slice (K : V → (ℝ × ℝ) × ℝ) : Prop := ∃ F : V → W,
  ContDiff ℝ (⊤ : ℕ∞) F ∧ Set.InjOn F disk ∧
  (∀ u ∈ disk, Function.Injective (fderiv ℝ F u)) ∧
  (∀ u ∈ circle, F u = ((K u).1, ((K u).2, 0))) ∧
  (∀ u : V, u.1^2 + u.2^2 < 1 → 0 < (F u).2.2) ∧
  (∀ u ∈ circle, fderiv ℝ (fun v => (F v).2.2) u ≠ 0)
theorem main : ∀ (K : V → (ℝ × ℝ) × ℝ) (p q s : Polynomial ℚ), certificate p q s →
  (∀ u ∈ circle, K u = ((ev p u.1, ev q u.1), u.2 * ev s u.1)) → slice K := by sorry
end OMA.S_mo_315059
