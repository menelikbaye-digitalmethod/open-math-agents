import Mathlib

/-!
# Limit cycles for analytic vector fields on the round sphere

Source: https://mathoverflow.net/questions/292986 (Ali Taghavi, 2018-02-14; CC BY-SA).
Credit: @Toolbloxindex

Is there an analytic vector field $X$,on $S^2$ which possess a limit cycle but $X $, satisfy $\nabla_X X =0$ or satisfy $\nabla_X JX= 0$ where $J$ is the standard almost complex structure of $S^2$ and $\nabla$ is the $LC$,connection associated to the standard metric of the sphere ?

Conventions: $S^2$ is the unit sphere in Mathlib's real Euclidean space indexed by
`Fin 3`, with the induced round metric and outward orientation. A real analytic
tangent field is represented by an ambient extension satisfying
`AnalyticOnNhd` on the sphere and orthogonality to the radius at every sphere
point. The standard $J$ is the cross product of the outward unit normal with
the tangent vector. The round Levi-Civita derivative is the orthogonal
projection of the ambient Fréchet derivative in the tangent direction, using
`HasFDerivAt`. A limit cycle is the image of a nonconstant `IsIntegralCurve`
in the sphere with real time and a strictly positive `Function.Periodic`
period. It has an open neighborhood containing no other periodic orbit
images. The two derivative equations are alternatives imposed on the whole
sphere.

Not stated here: The comment's claims that $J$ is parallel, that the two
equations are equivalent, that the integral curves under either condition
are geodesics, and that the only global solution of the equations is the
zero field.
-/

namespace OMA.S_mo_292986

open scoped RealInnerProductSpace

/-- The oriented real Euclidean three-space containing the sphere. -/
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere centered at the origin. -/
def roundSphere : Set Ambient := Metric.sphere 0 1

/-- An ambient extension of a real analytic field tangent to the unit sphere. -/
def IsAnalyticTangentField (X : Ambient → Ambient) : Prop :=
  AnalyticOnNhd ℝ X roundSphere ∧ (∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)

/-- On the oriented unit sphere, rotation by a right angle in the tangent plane at `x`. -/
def sphereJ (x v : Ambient) : Ambient :=
  WithLp.toLp 2 (crossProduct x.ofLp v.ofLp)

/-- At a unit point `x` in a tangent direction `v`, the round Levi-Civita derivative
of the restriction of `Y` is the tangent projection of its ambient derivative. -/
def HasRoundCovariantDerivativeAt (Y : Ambient → Ambient) (x v w : Ambient) : Prop :=
  ∃ D : Ambient →L[ℝ] Ambient,
    HasFDerivAt Y D x ∧ D v - ⟪x, D v⟫ • x = w

/-- A nonconstant integral curve of the autonomous field in the sphere with positive period. -/
def IsPeriodicTrajectory (X : Ambient → Ambient) (γ : ℝ → Ambient) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ (∃ s t : ℝ, γ s ≠ γ t) ∧
    Set.range γ ⊆ roundSphere ∧ IsIntegralCurve γ (fun _ => X)

/-- A limit cycle is a periodic orbit isolated from other periodic orbit images. -/
def HasLimitCycle (X : Ambient → Ambient) : Prop :=
  ∃ (γ : ℝ → Ambient) (T : ℝ) (U : Set Ambient),
    IsPeriodicTrajectory X γ T ∧ IsOpen U ∧ Set.range γ ⊆ U ∧
      ∀ (δ : ℝ → Ambient) (T' : ℝ),
        (IsPeriodicTrajectory X δ T' → Set.range δ ⊆ U → Set.range δ = Set.range γ)

theorem main :
    ∃ X : Ambient → Ambient,
      IsAnalyticTangentField X ∧ HasLimitCycle X ∧
        ((∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0) ∨
          (∀ x ∈ roundSphere,
            HasRoundCovariantDerivativeAt (fun y => sphereJ y (X y)) x (X x) 0)) := by
  sorry

end OMA.S_mo_292986
