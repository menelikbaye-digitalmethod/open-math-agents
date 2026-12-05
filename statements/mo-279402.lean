import Mathlib

/-! # Geometric properties of fine moduli space of representations of a bound quiver
Source: https://mathoverflow.net/questions/279402

Counterexample to automatic smoothness and normality. Take one vertex, one loop
with square zero, dimension one and the trivial character (all points stable).
After quotienting by line-bundle twists the loop is just a square-zero scalar:
endomorphisms of a line bundle are scalars, unchanged by change of basis.
The first assertion is the affine fine moduli universal property: each family
is obtained by unique base change from the universal scalar. The second says
the representing affine scheme is not even reduced, ruling out both properties.
-/
namespace OMA.S_mo_279402
open Polynomial

theorem main : ∀ (k : Type*) [Field k],
    let p : k[X] := X ^ 2
    let t := AdjoinRoot.root p
    t ^ 2 = 0 ∧
    (∀ (A : Type*) [CommRing A] [Algebra k A] (a : A), a ^ 2 = 0 →
      ∃! f : AdjoinRoot p →ₐ[k] A, f t = a) ∧ ¬ IsReduced (AdjoinRoot p) := by
  sorry

end OMA.S_mo_279402
