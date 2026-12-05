import Mathlib
/-! # The geometry of the group of automorphisms of a manifold
Source: https://mathoverflow.net/questions/423983

The premise that complete smooth vector fields form a Lie algebra would imply
closure under addition, already on the smooth manifold ℝ². Completeness here
means existence of a globally defined integral curve through every point.
-/
namespace OMA.S_mo_423983
abbrev Plane := ℝ × ℝ
def Complete (V : Plane → Plane) : Prop :=
  ∀ p : Plane, ∃ c : ℝ → Plane, c 0 = p ∧
    ∀ t, HasDerivAt c (V (c t)) t
theorem main : ∀ V W : Plane → Plane,
    ContDiff ℝ ⊤ V → ContDiff ℝ ⊤ W →
    Complete V → Complete W → Complete (fun p => V p + W p) := by sorry
end OMA.S_mo_423983
