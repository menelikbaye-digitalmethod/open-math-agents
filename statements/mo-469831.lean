import Mathlib
/-! # De Rham product decomposition theorem in a particular setting
https://mathoverflow.net/questions/469831

Counterexample in Cartesian coordinates on the Euclidean plane, the translation homogeneous space with trivial stabilizer. -/
namespace OMA.S_mo_469831
abbrev P := ℝ × ℝ
def sq (v : P) : ℝ := v.1^2 + v.2^2
/-- Euclidean geodesics are straight lines. -/
def geodesicSlices (f : P → ℝ) : Prop := ∀ p q : P, f p = f q → ∀ t : ℝ, f (p + t • (q-p)) = f p
def sliceAction (f : P → ℝ) : Prop :=
 (∀ a p q : P, f p = f q → f (a+p) = f (a+q)) ∧
 (∀ x y : ℝ, ∃ a : P, ∀ p, f p = x → f (a+p) = y)
/-- A smooth product chart satisfying the hypotheses but failing the Riemannian isometry test at zero. The partial derivatives of the inverse induce the slice metrics. -/
theorem main : ∃ e : P ≃ P, e 0 = 0 ∧ (∀ n : ℕ, ContDiff ℝ n (e : P → P) ∧ ContDiff ℝ n (e.symm : P → P)) ∧
 geodesicSlices (fun p => (e p).1) ∧ geodesicSlices (fun p => (e p).2) ∧
 sliceAction (fun p => (e p).1) ∧ sliceAction (fun p => (e p).2) ∧
 ∃ w : P, sq (fderiv ℝ (e.symm : P → P) 0 w) ≠ sq (fderiv ℝ (e.symm : P → P) 0 (w.1,0)) + sq (fderiv ℝ (e.symm : P → P) 0 (0,w.2)) := by sorry
end OMA.S_mo_469831
