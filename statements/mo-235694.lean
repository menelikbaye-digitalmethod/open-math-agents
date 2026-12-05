import Mathlib

/-!
# LCH topologies on Groups that are not group topologies

Source: https://mathoverflow.net/questions/235694
Credit: @yhay81

The question recalls Ellis's theorem (a locally compact Hausdorff topology on a group for which
left and right multiplication are separately continuous is a group topology) and asks for nice
locally compact Hausdorff examples where (i) left multiplication is continuous but right
multiplication is not, or (ii) left multiplication is continuous but inversion is not.

A comment observes that every example of (i) is an example of (ii), because if left
multiplication and inversion are continuous then so is right multiplication, as
`y x = (x⁻¹ y⁻¹)⁻¹`. The asker replies: "Indeed any two of (left multiplication, right
multiplication, and inverse) being continuous implies the third."

Stated here: that reply, for an arbitrary topology on a group. Left multiplication being
continuous means that every left translation `x ↦ g x` is continuous, and likewise for right
multiplication; the three implications are stated as a conjunction.

Not stated here: Ellis's theorem and the request for locally compact Hausdorff examples of
(i) and (ii).
-/

namespace OMA.S_mo_235694

/-- For any topology on a group, any two of "left translations are continuous", "right
translations are continuous" and "inversion is continuous" imply the third. -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G],
      ((∀ g : G, Continuous fun x => g * x) → (∀ g : G, Continuous fun x => x * g) →
          Continuous fun x : G => x⁻¹) ∧
      ((∀ g : G, Continuous fun x => g * x) → (Continuous fun x : G => x⁻¹) →
          ∀ g : G, Continuous fun x => x * g) ∧
      ((∀ g : G, Continuous fun x => x * g) → (Continuous fun x : G => x⁻¹) →
          ∀ g : G, Continuous fun x => g * x) := by
  sorry

end OMA.S_mo_235694
