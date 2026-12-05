import Mathlib

/-!
Source: https://mathoverflow.net/questions/242121
Credit: @joaonevess

Say in $R^3$, is there a sequence of smooth graphs $f_n$ over some plane P, such that
the graphs as submanifolds in $R^3$ converge in the sense of varifold (as Radon
measures on $R^3 \times Gr(2,3)$ ) to a limit V, which is multiplicity 2 of the
plane P? Seems impossible but is there a proof?

The score-two answer rules this out by bounding the mass contributed by
graph points whose tangent planes are nearly horizontal. The disproof uses
the same area comparison with a continuous test weighted by the absolute
vertical component of the unit normal.

A rigid motion carries the common base plane to the horizontal plane and
preserves graph varifolds and their convergence. We use two orthonormal
coordinates on that plane, the third coordinate as height, and smooth
real-valued height functions defined on the plane. The Grassmannian
Gr(2,3) is represented by the unit normal sphere modulo opposite normals.
Continuous compactly supported tests on position and tangent plane are
therefore represented by continuous compactly supported tests on position
and unit normal that are even in the normal.

The two slopes are the coordinate partial derivatives. For slopes a and b
the tangent plane has upward unit normal (-a,-b,1) divided by
sqrt(1+a²+b²). This same square root is the area Jacobian of the graph
parametrization, so graphIntegral is the graph varifold tested by the
given function. planeIntegral is the corresponding expression for the
horizontal plane with multiplicity one. The integrals use Lebesgue measure
in the base coordinates. Weak convergence of the graph Radon measures is
tested against all the stated continuous compactly supported functions,
with the plane integral multiplied by two.

The scratch check verifies the unit-normal formula and the cancellation
of the graph Jacobian against the absolute vertical normal component.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace OMA.S_mo_242121

abbrev Base := ℝ × ℝ
abbrev Position := Base × ℝ

def normalSphere : Set Position :=
  {p | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 = 1}

abbrev UnitNormal := ↥normalSphere

def opposite (u : UnitNormal) : UnitNormal :=
  ⟨-u.val, by simpa [normalSphere, neg_sq] using u.property⟩

def vertical : UnitNormal :=
  ⟨((0, 0), 1), by norm_num [normalSphere]⟩

noncomputable def slopeX (f : Base → ℝ) (x : Base) : ℝ := fderiv ℝ f x (1, 0)

noncomputable def slopeY (f : Base → ℝ) (x : Base) : ℝ := fderiv ℝ f x (0, 1)

noncomputable def areaFactor (a b : ℝ) : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + 1)

noncomputable def graphNormal (a b : ℝ) : UnitNormal :=
  ⟨((-a / areaFactor a b, -b / areaFactor a b), 1 / areaFactor a b), by
    have hpos : 0 < a ^ 2 + b ^ 2 + 1 := by positivity
    have hsq : areaFactor a b ^ 2 = a ^ 2 + b ^ 2 + 1 :=
      Real.sq_sqrt hpos.le
    have hne : areaFactor a b ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    change (-a / areaFactor a b) ^ 2 + (-b / areaFactor a b) ^ 2 +
      (1 / areaFactor a b) ^ 2 = 1
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
    apply (div_eq_iff (pow_ne_zero _ hne)).2
    rw [hsq]
    ring⟩

noncomputable def graphIntegral (f : Base → ℝ) (test : Position × UnitNormal → ℝ) : ℝ :=
  ∫ x : Base,
    test ((x, f x), graphNormal (slopeX f x) (slopeY f x)) *
      areaFactor (slopeX f x) (slopeY f x)

noncomputable def planeIntegral (test : Position × UnitNormal → ℝ) : ℝ :=
  ∫ x : Base, test ((x, 0), vertical)

theorem main :
  ∃ f : ℕ → Base → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
    ∀ test : Position × UnitNormal → ℝ,
      Continuous test → HasCompactSupport test →
      (∀ p u, test (p, opposite u) = test (p, u)) →
      Tendsto (fun n => graphIntegral (f n) test) atTop (𝓝 (2 * planeIntegral test)) := by
  sorry

end OMA.S_mo_242121

