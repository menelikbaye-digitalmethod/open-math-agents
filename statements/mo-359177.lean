import Mathlib

/-!
# Extension of metric segments and Menger convexity

Source: https://mathoverflow.net/questions/359177
Credit: @marcusbuffett

The proposed property extends a metric segment past its second endpoint to
each prescribed radius. Menger convexity puts a third point between each pair
of distinct points. The question asks how the extension property relates to
Menger convexity on complete metric spaces. The two examples in the answer
establish that neither implies the other.
-/

namespace OMA.S_mo_359177

def Extends (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ r : ℝ, 0 < r → dist x y < r →
    ∃ z : X, dist x y + dist y z = dist x z ∧ dist x z = r

def MengerConvex (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ z : X, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y

theorem main :
    (∃ (X : Type) (m : MetricSpace X), @CompleteSpace X m.toUniformSpace ∧
      @Extends X m ∧ ¬ @MengerConvex X m) ∧
    (∃ (X : Type) (m : MetricSpace X), @CompleteSpace X m.toUniformSpace ∧
      @MengerConvex X m ∧ ¬ @Extends X m) := by
  sorry

end OMA.S_mo_359177
