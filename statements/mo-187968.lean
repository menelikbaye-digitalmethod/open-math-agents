import Mathlib

/-!
# Free action of `ℤ(2^∞)` on a compact space

Source: https://mathoverflow.net/questions/187968
Credit: @huddster2000

The question (Ali Taghavi): assume that `X` is a compact Hausdorff space such that for every
`n ∈ ℕ` there is a free action of `ℤ/2ⁿℤ` on `X`. Must the Prüfer group `ℤ(2^∞)` act freely on
`X`? The actions for different `n` are not assumed to be compatible with the inclusions
`ℤ/2ⁿℤ ⊆ ℤ/2ⁿ⁺¹ℤ`. (A comment by Qiaochu Yuan confirms that the intended word is must; the
answer on the page gives one space with a free `ℤ(2^∞)`-action but does not settle the question.)

Conventions:
* `X` is a compact Hausdorff topological space in `Type`.
* An action of a group on the space `X` is an action by homeomorphisms: an `AddAction` in which
  each group element acts continuously (its inverse is the action of the negative element, so
  each element acts by a homeomorphism). It is free when no nonzero element fixes a point.
* `ℤ/2ⁿℤ` is `ZMod (2 ^ n)`. The Prüfer group `ℤ(2^∞)` is the `2`-primary component of the
  circle group `ℝ/ℤ` (`AddCircle 1`), i.e. its elements of `2`-power order.
* The source asks a yes/no question; `main` states the affirmative answer, and a disproof
  answers no.
-/

namespace OMA.S_mo_187968

/-- The Prüfer `2`-group `ℤ(2^∞)`, as the `2`-primary component of `ℝ/ℤ`. -/
abbrev Prufer2 : Type := AddCommGroup.primaryComponent (AddCircle (1 : ℝ)) 2

/-- An action of `G` on the space `X` by homeomorphisms that is free. -/
def IsFreeAction (G X : Type) [AddGroup G] [TopologicalSpace X] (a : AddAction G X) : Prop :=
  letI := a
  (∀ g : G, Continuous fun x : X => g +ᵥ x) ∧ ∀ g : G, g ≠ 0 → ∀ x : X, g +ᵥ x ≠ x

/-- If a compact Hausdorff space admits a free action of `ℤ/2ⁿℤ` for every `n`, then it admits
a free action of the Prüfer group `ℤ(2^∞)`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∀ n : ℕ, ∃ a : AddAction (ZMod (2 ^ n)) X, IsFreeAction (ZMod (2 ^ n)) X a) →
        ∃ a : AddAction Prufer2 X, IsFreeAction Prufer2 X a := by
  sorry

end OMA.S_mo_187968
