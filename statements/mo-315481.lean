import Mathlib

namespace OMA.S_mo_315481

abbrev Point := ℝ × ℝ × ℝ
def dot (x y : Point) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
abbrev Sphere := {x : Point // dot x x = 1}
abbrev ParameterCircle := {p : ℝ × ℝ // p.1^2 + p.2^2 = 1}

def latitude (h r : ℝ) (p : ParameterCircle) : Point := (r*p.val.1, r*p.val.2, h)
def latitudeTangent (p : ParameterCircle) : Point := (-p.val.2, p.val.1, 0)

/-- Funk transform of density supported on an embedded curve.
Source: https://mathoverflow.net/questions/315481

A sufficient condition is an inverse-square-root band profile. The curve is a
small circle, with constant density relative to arc length. `latitudeTangent`
is its oriented unit tangent for `r > 0`. At regular intersections the Funk
transform of a curve density is the sum of the density divided by the absolute
normal component of the unit tangent (the delta-function or coarea formula).
Values on the two tangency latitudes are not prescribed: these latitudes have
zero surface area, and the transformed density is read almost everywhere.
-/
theorem main :
    ∀ (r c : ℝ) (f : Sphere → ℝ), 0 < r → r < 1 → 0 < c →
      (∀ n : Sphere, n.val.2.2^2 ≠ r^2 →
        f n = if n.val.2.2^2 < r^2 then
          2*c*r / Real.sqrt (r^2 - n.val.2.2^2) else 0) →
      ∃ h : ℝ, 0 < h ∧
        Topology.IsEmbedding (latitude h r) ∧
        (∀ p : ParameterCircle, dot (latitude h r p) (latitude h r p) = 1) ∧
        ∀ n : Sphere, ∃ I : Finset ParameterCircle,
          (∀ p : ParameterCircle, p ∈ I ↔ dot n.val (latitude h r p) = 0) ∧
          (n.val.2.2^2 ≠ r^2 →
            (∀ p ∈ I, dot n.val (latitudeTangent p) ≠ 0) ∧
            f n = ∑ p ∈ I, c / |dot n.val (latitudeTangent p)|) := by sorry

end OMA.S_mo_315481
