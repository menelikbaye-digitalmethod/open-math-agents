import Mathlib

/-!
# Topologically transitive, pointwise minimal, non-minimal flows

Source: https://mathoverflow.net/questions/228261
Credit: @petepp2

Let a group `T` act by homeomorphisms on a nonempty compact Hausdorff space `X`. The flow is:
- topologically transitive if for all nonempty open `U, V` some `t` has `tU ∩ V ≠ ∅`;
- pointwise minimal if every orbit closure is a minimal flow;
- minimal if every orbit is dense.

For countable `T`, transitive and pointwise minimal flows are minimal. Are there (necessarily
uncountable) `T` and `X` with a transitive, pointwise minimal flow that is not minimal?

`T` is a discrete group acting by homeomorphisms. A closed invariant set is minimal when every
orbit in it is dense in it, which for orbit closures reads `cl(Ty) = cl(Tx)` for all
`y ∈ cl(Tx)`. We state the existence form.
-/

namespace OMA.S_mo_228261

/-- MathOverflow 228261: a transitive, pointwise minimal, non-minimal flow exists. -/
theorem main : ∃ (T : Type) (_ : Group T) (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (_ : T2Space X) (_ : Nonempty X) (_ : MulAction T X), (∀ t : T, Continuous fun x : X => t • x) ∧
    (∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ t : T, ((fun x => t • x) '' U ∩ V).Nonempty) ∧
    (∀ x y : X, y ∈ closure (MulAction.orbit T x) →
      closure (MulAction.orbit T y) = closure (MulAction.orbit T x)) ∧
    ∃ x : X, closure (MulAction.orbit T x) ≠ Set.univ := by
  sorry

end OMA.S_mo_228261
