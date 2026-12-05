import Mathlib

/-!
# Willmore energy of a Möbius band spanning a great circle

Source: https://arxiv.org/html/2609.26745, Conjecture 4.

The strip |v| ≤ π/2 modulo (u,v) ↦ (u+π,-v) is a Möbius band.
Its entire boundary is parametrized once by v = π/2 and 0 ≤ u < 2π.
The boundary geodesic curvature term vanishes because the boundary is a
great circle in the sphere.

The mean curvature vector is the trace of the second fundamental form.
We take the metric trace of the ambient second derivatives and remove its
components along the position vector and the surface tangent plane.

The Lawson immersion is minimal. In these coordinates its metric is
diag(4 cos² v + sin² v, 1), so its Willmore energy equals its area.
-/

namespace OMA.S_arxiv_2609_26745

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Lift := ℝ → ℝ → Ambient

noncomputable def du (f : Lift) (u v : ℝ) : Ambient :=
  deriv (fun t => f t v) u

noncomputable def dv (f : Lift) (u v : ℝ) : Ambient :=
  deriv (f u) v

noncomputable def dot (x y : Ambient) : ℝ := inner ℝ x y

noncomputable def metricDet (f : Lift) (u v : ℝ) : ℝ :=
  let a := du f u v
  let b := dv f u v
  dot a a * dot b b - (dot a b) ^ 2

def greatCircle : Set Ambient := {x | ‖x‖ = 1 ∧ x 0 = 0 ∧ x 1 = 0}

def SpansGreatCircle (f : Lift) : Prop :=
  ContDiff ℝ 2 (Function.uncurry f) ∧
  (∀ (u : ℝ) (v : ℝ), |v| ≤ Real.pi / 2 →
    f (u + Real.pi) (-v) = f u v ∧ ‖f u v‖ = 1 ∧ 0 < metricDet f u v) ∧
  Set.BijOn (fun u => f u (Real.pi / 2)) (Set.Ico 0 (2 * Real.pi)) greatCircle

noncomputable def meanCurvature (f : Lift) (u v : ℝ) : Ambient :=
  let a := du f u v
  let b := dv f u v
  let e := dot a a
  let g := dot b b
  let h := dot a b
  let D := metricDet f u v
  let uu := deriv (fun t => du f t v) u
  let uv := deriv (du f u) v
  let vv := deriv (dv f u) v
  let trace := (g / D) • uu - (2 * h / D) • uv + (e / D) • vv
  let alongA := (g * dot trace a - h * dot trace b) / D
  let alongB := (e * dot trace b - h * dot trace a) / D
  trace - dot trace (f u v) • f u v - alongA • a - alongB • b

noncomputable def willmore (f : Lift) : ℝ :=
  ∫ u in 0..Real.pi, ∫ v in (-Real.pi / 2)..(Real.pi / 2),
    (1 + ‖meanCurvature f u v‖ ^ 2 / 4) * Real.sqrt (metricDet f u v)

noncomputable def lawsonArea : ℝ :=
  Real.pi * ∫ v in (-Real.pi / 2)..(Real.pi / 2),
    Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)

theorem main : ∀ f : Lift, SpansGreatCircle f → lawsonArea ≤ willmore f := by
  sorry

end OMA.S_arxiv_2609_26745
