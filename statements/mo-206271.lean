import Mathlib
/-! # Extension of the projectivized gradient of a harmonic function
https://mathoverflow.net/questions/206271

Necessary flat two-torus instance in periodic coordinates. A smooth projective
line has locally a smooth nonzero representative in a projective chart.
-/
namespace OMA.S_mo_206271
open scoped ContDiff
abbrev P := ℝ × ℝ
noncomputable def dx (f : P → ℝ) (p : P) := deriv (fun s => f (s,p.2)) p.1
noncomputable def dy (f : P → ℝ) (p : P) := deriv (fun s => f (p.1,s)) p.2
theorem main : ∀ (f : P → ℝ) (eig : ℝ), ContDiff ℝ ∞ f → (∃ p, f p ≠ 0) →
 (∀ x y, f (x+2*Real.pi,y) = f (x,y)) → (∀ x y, f (x,y+2*Real.pi) = f (x,y)) →
 (∀ p, dx (dx f) p + dy (dy f) p = eig * f p) →
 ∃ (U : Set P) (v : P → P), IsOpen U ∧ (0:P) ∈ U ∧ ContDiffOn ℝ ∞ v U ∧
 (∀ p ∈ U, v p ≠ 0) ∧ ∀ p ∈ U, dx f p * (v p).2 = dy f p * (v p).1 := by sorry
end OMA.S_mo_206271
