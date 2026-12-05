import Mathlib
/-! # Approximating the lateral surface area of a generalized cylinder with arc lengths of cross section curves
https://mathoverflow.net/questions/397903 -/
namespace OMA.S_mo_397903
open Set
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def U (F : ℝ → ℝ → E) (s t : ℝ) := deriv (fun x => F x t) s
noncomputable def V (F : ℝ → ℝ → E) (s t : ℝ) := deriv (F s) t
noncomputable def J (F : ℝ → ℝ → E) (s t : ℝ) := Real.sqrt (‖U F s t‖^2 * ‖V F s t‖^2 - inner ℝ (U F s t) (V F s t) ^ 2)
noncomputable def L (F : ℝ → ℝ → E) (s : ℝ) := ∫ t in (0:ℝ)..1, ‖V F s t‖
noncomputable def area (F : ℝ → ℝ → E) (a b : ℝ) := ∫ s in a..b, ∫ t in (0:ℝ)..1, J F s t
/-- A sufficient-condition estimate: bounded variation rate of circumferential speed, noncollapsing longitudinal speed and uniformly transverse parameter lines. -/
theorem main : ∀ (F : ℝ → ℝ → E) (r : ℝ → E) (a b m q K : ℝ), a < b → 0 < m → 0 < q → q ≤ 1 → 0 ≤ K →
 ContDiff ℝ 1 (Function.uncurry F) → ContDiff ℝ 1 r →
 (∀ s ∈ Icc a b, ‖deriv r s‖ = 1 ∧ Function.Periodic (F s) 1 ∧ InjOn (F s) (Ico 0 1) ∧ ∀ t, inner ℝ (F s t - r s) (deriv r s) = 0 ∧ V F s t ≠ 0) →
 (∀ s ∈ Icc a b, ∀ z ∈ Icc a b, s ≠ z → Disjoint (range (F s)) (range (F z))) →
 Continuous (Function.uncurry (U F)) → Continuous (Function.uncurry (V F)) →
 (∀ s ∈ Icc a b, ∀ t ∈ Icc 0 1, m ≤ ‖U F s t‖ ∧ (inner ℝ (U F s t) (V F s t))^2 ≤ (1-q^2)*‖U F s t‖^2*‖V F s t‖^2) →
 (∀ s ∈ Icc a b, ∀ z ∈ Icc a b, ∀ t ∈ Icc 0 1, |‖V F s t‖ - ‖V F z t‖| ≤ K*|s-z|) →
 m*q*(b-a)*(L F a + L F b - K*(b-a))/2 ≤ area F a b := by sorry
end OMA.S_mo_397903
