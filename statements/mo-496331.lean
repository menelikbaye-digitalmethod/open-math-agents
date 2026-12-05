import Mathlib
/-! # What is the derivative of a Killing field-valued function?
Source: https://mathoverflow.net/questions/496331

Counterexample in the standard flat symmetric space R², in global Cartesian
coordinates. Its metric is `dot`; its Levi-Civita derivative is the ordinary
Fréchet derivative. The Euclidean isometry Lie algebra has coordinates
(a,b,w), acting by (a-w*y,b+w*x). The constant section (0,0,1) is rotation.
We verify smoothness, the Killing equation, the point reflections preserving
the metric, and failure of the proposed identity. Thus this is a counterexample,
not an assertion that the proposed identity holds.
-/
namespace OMA.S_mo_496331
abbrev Plane := ℝ × ℝ
abbrev LieAlg := (ℝ × ℝ) × ℝ
def dot (v w : Plane) : ℝ := v.1*w.1 + v.2*w.2
def alpha (x : Plane) (a : LieAlg) : Plane :=
  (a.1.1 - a.2*x.2, a.1.2 + a.2*x.1)
def u (_ : Plane) : LieAlg := ((0,0),1)
def J : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
theorem main :
    (∀ p x y : Plane, dot ((2 • p - x) - (2 • p - y))
      ((2 • p - x) - (2 • p - y)) = dot (x-y) (x-y)) ∧
    ContDiff ℝ ⊤ (fun x : Plane => alpha x (u x)) ∧
    (∀ x : Plane, HasFDerivAt (fun y => alpha y (u y)) J x) ∧
    (∀ v w : Plane, dot (J v) w + dot v (J w) = 0) ∧
    (∀ x : Plane, fderiv ℝ (fun y => alpha y (u y)) x (1,0) ≠
      alpha x (fderiv ℝ u x (1,0))) := by sorry
end OMA.S_mo_496331
