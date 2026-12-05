import Mathlib

/-!
# Connected summands of the smooth 2-dimensional unknot

Source: https://mathoverflow.net/questions/404719

If the connected sum of two smooth 2-knots is unknotted, must each summand
be unknotted? We use long 2-knots, obtained by puncturing at a standard local
disk. Each knot agrees with the coordinate plane outside a disk. Placing the
two knotted disks in disjoint parallel cylinders gives the connected sum,
and unknottedness is smooth ambient isotopy to the coordinate plane.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_404719

open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := Plane × Plane

/-- The standard long unknot. -/
def standardPlane (x : Plane) : Ambient :=
  (x, 0)

/-- A smooth long knot with its nonstandard disk inside the unit cylinder. -/
def IsLongKnot (f : Plane → Ambient) : Prop :=
  ContDiff ℝ ∞ f ∧ Topology.IsEmbedding f ∧
    (∀ x, Function.Injective (fderiv ℝ f x)) ∧
    (∀ x, 1 ≤ ‖x‖ → f x = standardPlane x) ∧
    ∀ x, ‖x‖ < 1 → ‖(f x).1‖ < 1

/-- Juxtapose the knotted disks using a translation by three units. -/
noncomputable def connectedSum (f g : Plane → Ambient) (x : Plane) : Ambient :=
  let a : Plane := EuclideanSpace.single 0 3
  if ‖x‖ < 1 then f x
  else if ‖x - a‖ < 1 then g (x - a) + standardPlane a
  else standardPlane x

/-- The image is carried to the standard plane by a compactly supported smooth ambient isotopy. -/
def IsUnknotted (f : Plane → Ambient) : Prop :=
  ∃ h : ℝ × Ambient → Ambient,
    ContDiff ℝ ∞ h ∧ (∀ x, h (0, x) = x) ∧
      (∃ K : Set Ambient, IsCompact K ∧ ∀ t x, x ∉ K → h (t, x) = x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ inv : Ambient → Ambient,
        ContDiff ℝ ∞ inv ∧
          Function.LeftInverse inv (fun x => h (t, x)) ∧
          Function.RightInverse inv (fun x => h (t, x))) ∧
      (fun x => h (1, x)) '' Set.range f = Set.range standardPlane

theorem main :
    ∀ f g : Plane → Ambient, IsLongKnot f → IsLongKnot g →
      IsUnknotted (connectedSum f g) → IsUnknotted f ∧ IsUnknotted g := by
  sorry

end OMA.S_mo_404719
