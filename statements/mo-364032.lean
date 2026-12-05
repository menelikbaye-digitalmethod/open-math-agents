import Mathlib

/-!
# Projectivity of compact ordered spaces

Source: https://mathoverflow.net/questions/364032
Credit: @futurum-dev

Which compact pospaces are projective, analogously to Gleason's characterization
for compact Hausdorff spaces? A compact pospace has a closed partial order, and
its maps are continuous and monotone. We use projectivity with respect to
surjections, as explicitly requested in the asker's clarification.
The answer is precisely the extremally disconnected compact spaces equipped
with the equality order.
-/

namespace OMA.S_mo_364032

universe u

def ProjectiveForSurjections (X : Type u) [TopologicalSpace X] [PartialOrder X] : Prop :=
  ∀ (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z]
    [PartialOrder Y] [PartialOrder Z] [CompactSpace Y] [CompactSpace Z]
    [OrderClosedTopology Y] [OrderClosedTopology Z]
    (f : X → Z) (g : Y → Z), Continuous f → Monotone f →
    Continuous g → Monotone g → Function.Surjective g →
      ∃ h : X → Y, Continuous h ∧ Monotone h ∧ g ∘ h = f

theorem main : ∀ (X : Type u) [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [OrderClosedTopology X],
    ProjectiveForSurjections X ↔
      ExtremallyDisconnected X ∧ (∀ x y : X, x ≤ y → x = y) := by
  sorry

end OMA.S_mo_364032
