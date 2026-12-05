import Mathlib

/-! # What does it mean for a form to have a meromorphic extension?
https://mathoverflow.net/questions/358769

Test the proposed criterion in the punctured unit disc. Write `x = exp w`
on its logarithmic cover. Suppress the common factor `dx` and write the
form as `h w • e` in a multivalued flat basis. The multiplier of `h` is
the inverse of that of `e`. Thus `exp (a*w) • e` is the single-valued
logarithmic extension frame (connection form `a dx/x`). A meromorphic
extension in this frame means that the coefficient is a meromorphic germ.
The proposed expression instead has a holomorphic numerator in the flat
basis itself. Rescaling that basis by a constant is absorbed in `f`.
-/
namespace OMA.S_mo_358769
open Complex

theorem main : ∀ (a : ℂ) (h : ℂ → ℂ),
    DifferentiableOn ℂ h {w | w.re < 0} →
    (∀ w : ℂ, w.re < 0 → h (w + 2 * (Real.pi : ℂ) * I) =
      exp (a * (2 * (Real.pi : ℂ) * I)) * h w) →
    ((∃ (g : ℂ → ℂ) (r : ℝ), MeromorphicAt g 0 ∧ 0 < r ∧ r ≤ 1 ∧
        ∀ w : ℂ, ‖exp w‖ < r → h w = exp (a*w) * g (exp w)) ↔
     (∃ (f : ℂ → ℂ) (m : ℤ) (r : ℝ), AnalyticAt ℂ f 0 ∧ 0 < r ∧ r ≤ 1 ∧
        ∀ w : ℂ, ‖exp w‖ < r → h w = f (exp w) / (exp w)^m)) := by sorry
end OMA.S_mo_358769
