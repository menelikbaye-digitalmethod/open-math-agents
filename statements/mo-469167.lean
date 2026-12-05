import Mathlib

/-!
# How many cap sets are there?

The question asks what is known about the number of cap sets of maximum size in `𝔽₃ⁿ`; it recalls that
in dimension 4 (the game of SET) the maximum size is 20 and that there are 682344 cap sets of that size.
Formalized here: the plane `𝔽₃²`. A cap set has no three distinct points on a line, which in `𝔽₃ⁿ`
means no three distinct points with sum zero. In the plane the maximum size is 4, and exactly 54 cap
sets have size 4.

Source: https://mathoverflow.net/questions/469167
-/

namespace OMA.S_mo_469167

/-- `S` is a cap set in `𝔽₃²`: no three distinct points of `S` lie on a line, i.e. sum to zero. -/
abbrev IsCap (S : Finset (ZMod 3 × ZMod 3)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0

theorem main :
    (∀ S : Finset (ZMod 3 × ZMod 3), IsCap S → S.card ≤ 4) ∧
    ((Finset.univ : Finset (Finset (ZMod 3 × ZMod 3))).filter
      (fun S => IsCap S ∧ S.card = 4)).card = 54 := by
  sorry

end OMA.S_mo_469167
