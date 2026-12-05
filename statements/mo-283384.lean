import Mathlib

/-! # Can I know the cohomology of a group by knowing the cohomology of its composition factors?
https://mathoverflow.net/questions/283384

We test determination by the factors alone. Already for a composition series
of length two this would force the following necessary degree-one invariance.
We use additive notation (not assuming the groups are abelian). For a trivial
action every inhomogeneous 1-coboundary `g ↦ g • a - a` is zero, so the group
of 1-cocycles itself models the first cohomology group.
-/
namespace OMA.S_mo_283384

def H1Trivial (G A : Type) [AddGroup G] [AddCommGroup A] :=
  { f : G → A // ∀ x y, f (x + y) = f x + f y }

/-- With simple end groups this short exact sequence exhibits precisely the two factors. -/
def Extension (N G Q : Type) [AddGroup N] [AddGroup G] [AddGroup Q] : Prop :=
  ∃ (i : N →+ G) (p : G →+ Q), Function.Injective i ∧ Function.Surjective p ∧
    ∀ x, p x = 0 ↔ ∃ n, i n = x

theorem main : ∀ (N Q G D : Type) [AddGroup N] [AddGroup Q] [AddGroup G] [AddGroup D]
    [Finite N] [Finite Q] [Finite G] [Finite D] [IsSimpleAddGroup N] [IsSimpleAddGroup Q],
    Extension N G Q → Extension N D Q → ∀ (A : Type) [AddCommGroup A],
    Nonempty (H1Trivial G A ≃ H1Trivial D A) := by sorry

end OMA.S_mo_283384
