import Mathlib

/-!
# Extension of functions with commuting Hessians

Source: https://mathoverflow.net/questions/442256
Credit: @strickvl

On the unit circle the explicit functions are cos(2θ) and sin(2θ).
Away from the origin they are homogeneous of degree one.
-/

noncomputable section

namespace OMA.S_mo_442256
abbrev Plane := ℝ × ℝ
def ex : Plane := (1, 0)
def ey : Plane := (0, 1)
def part (f : Plane → ℝ) (v z : Plane) : ℝ := fderiv ℝ f z v
def rad2 (z : Plane) : ℝ := z.1^2 + z.2^2
def circle (t : ℝ) : Plane := (Real.cos t, Real.sin t)
def ca (z : Plane) : ℝ := (z.1^2 - z.2^2) / Real.sqrt (rad2 z)
def cb (z : Plane) : ℝ := (2*z.1*z.2) / Real.sqrt (rad2 z)
end OMA.S_mo_442256
namespace OMA.S_mo_442256

def hessian (f : Plane → ℝ) (z : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![part (part f ex) ex z, part (part f ex) ey z;
     part (part f ey) ex z, part (part f ey) ey z]

def HessiansCommute (f g : Plane → ℝ) (z : Plane) : Prop :=
  hessian f z * hessian g z = hessian g z * hessian f z

end OMA.S_mo_442256
namespace OMA.S_mo_442256
open scoped ContDiff Topology

/-- Smooth traces extend to commuting Hessians along a straight segment.
The two explicit functions on the punctured plane give collar data on the
unit circle that admit no smooth commuting extension to the disk. An open
convex neighborhood of the circle contains its convex hull, the closed disk.
A solution on a neighborhood of the closed disk restricts to such a set. -/
theorem main :
    (∀ (I : Set ℝ), IsOpen I → ∀ a b : ℝ → ℝ,
      ContDiffOn ℝ ∞ a I → ContDiffOn ℝ ∞ b I →
      ∃ F G : Plane → ℝ,
        ContDiffOn ℝ ∞ F (Prod.fst ⁻¹' I) ∧ ContDiffOn ℝ ∞ G (Prod.fst ⁻¹' I) ∧
        (∀ x ∈ I, F (x,0) = a x ∧ G (x,0) = b x) ∧
        ∀ z : Plane, z.1 ∈ I → HessiansCommute F G z) ∧
    ContDiffOn ℝ ∞ ca {z | 0 < rad2 z} ∧ ContDiffOn ℝ ∞ cb {z | 0 < rad2 z} ∧
    (∀ z, 0 < rad2 z → HessiansCommute ca cb z) ∧
    ¬ ∃ (s : Set Plane) (F G : Plane → ℝ),
        IsOpen s ∧ Convex ℝ s ∧ (∀ t, circle t ∈ s) ∧
        ContDiffOn ℝ ∞ F s ∧ ContDiffOn ℝ ∞ G s ∧
        (∀ z ∈ s, HessiansCommute F G z) ∧
        (∀ t, F =ᶠ[𝓝 (circle t)] ca) ∧ (∀ t, G =ᶠ[𝓝 (circle t)] cb) := by
  sorry

end OMA.S_mo_442256
