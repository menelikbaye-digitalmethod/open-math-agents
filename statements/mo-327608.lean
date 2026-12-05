import Mathlib
/-! # Measuring how suboptimal control is
https://mathoverflow.net/questions/327608

An exact objective-gap identity and remainder-envelope bounds for arbitrary deviations from a stationary reference in a time-dependent linear system. -/
namespace OMA.S_mo_327608
open MeasureTheory
theorem main : ∀ {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
 (a b : ℝ) (hab : a ≤ b) (A : ℝ → E →L[ℝ] E) (B : ℝ → U →L[ℝ] E)
 (x y : ℝ → E) (u v : ℝ → U) (L : ℝ → E × U → ℝ) (F : E → ℝ)
 (D : ℝ → E × U →L[ℝ] ℝ) (p q : ℝ → E →L[ℝ] ℝ)
 (hD : ∀ t ∈ Set.Icc a b, HasFDerivAt (L t) (D t) (x t,u t)) (hF : HasFDerivAt F (p b) (x b))
 (hx : ∀ t ∈ Set.Icc a b, HasDerivAt x (A t (x t) + B t (u t)) t)
 (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (A t (y t) + B t (v t)) t) (hi : y a = x a)
 (hp : ∀ t ∈ Set.Icc a b, HasDerivAt p (q t) t)
 (hadj : ∀ t ∈ Set.Icc a b, ∀ z : E, q t z = - D t (z,0) - p t (A t z))
 (hstat : ∀ t ∈ Set.Icc a b, ∀ w : U, D t (0,w) + p t (B t w) = 0),
 let l := fun t => L t (x t,u t)
 let k := fun t => L t (y t,v t)
 let d := fun t => D t (y t-x t,v t-u t)
 let r := fun t => k t-l t-d t
 let s := F (y b)-F (x b)-p b (y b-x b)
 let gap := ((∫ t in a..b, k t) + F (y b))-((∫ t in a..b, l t) + F (x b))
 IntervalIntegrable k volume a b → IntervalIntegrable l volume a b → IntervalIntegrable d volume a b →
 gap = (∫ t in a..b, r t) + s ∧ ∀ lo up : ℝ → ℝ, IntervalIntegrable lo volume a b → IntervalIntegrable up volume a b → (∀ t ∈ Set.Icc a b, lo t ≤ r t ∧ r t ≤ up t) → (∫ t in a..b, lo t) + s ≤ gap ∧ gap ≤ (∫ t in a..b, up t) + s := by sorry
end OMA.S_mo_327608
