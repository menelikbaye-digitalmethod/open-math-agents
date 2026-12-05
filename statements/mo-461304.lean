import Mathlib

/-!
# Are the automorphisms of the power semigroup of a cancellative semigroup cardinality-preserving?

Source: https://mathoverflow.net/questions/461304

Let `S` be a semigroup and `𝒫(S)` its power semigroup: the non-empty subsets of `S` with
the product `XY = {xy : x ∈ X, y ∈ Y}`. An automorphism of `𝒫(S)` is a bijection `f` of
the non-empty subsets with `f(XY) = f(X) f(Y)`.

Question (true or false): if `S` is cancellative, then `|f(X)| = |X|` for every automorphism
`f` of `𝒫(S)` and every non-empty `X ⊆ S`. This statement records the "true" answer.
Cardinalities are cardinal numbers, so infinite `X` are included.
-/

namespace OMA.S_mo_461304

open Pointwise

/-- The non-empty subsets of `S`, the carrier of the power semigroup. -/
abbrev NESet (S : Type) : Type := {X : Set S // X.Nonempty}

/-- The product of two non-empty subsets. -/
def nmul {S : Type} [Semigroup S] (X Y : NESet S) : NESet S :=
  ⟨X.1 * Y.1, X.2.mul Y.2⟩

theorem main : ∀ (S : Type) [Semigroup S] [IsCancelMul S] (f : NESet S ≃ NESet S),
    (∀ X Y : NESet S, f (nmul X Y) = nmul (f X) (f Y)) →
    ∀ X : NESet S, Cardinal.mk ↥((f X).1) = Cardinal.mk ↥(X.1) := by
  sorry

end OMA.S_mo_461304
