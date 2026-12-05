import Mathlib

/-! Source: https://mathoverflow.net/questions/352231 -/

open TopologicalSpace Cardinal
open scoped Cardinal

namespace OMA.S_mo_352231

/-- For a proposed preimage assignment on open sets, the possible
images of one point form its fiber of incidence profiles. -/
def profileFiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P : Opens Y → Opens X) (x : X) : Type :=
  {y : Y // ∀ U : Opens Y, y ∈ U ↔ x ∈ P U}

/-- Sum over all proposed preimage assignments. Each summand is a
cardinal product of pointwise fiber sizes, including zero when a point
has an unrealizable profile. -/
theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    #(C(X, Y)) = Cardinal.sum (fun P : Opens Y → Opens X =>
      Cardinal.prod fun x : X => #(profileFiber P x)) := by sorry

end OMA.S_mo_352231
