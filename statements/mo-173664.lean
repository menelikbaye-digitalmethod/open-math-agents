import Mathlib

/-!
# Pursuing an abelian categorical proof of the Zassenhaus Lemma

Source: MathOverflow (not formalized), https://mathoverflow.net/questions/173664
Credit: @fabiengrilleau

The question. In an abelian category, let `M' ≤ M` and `N' ≤ N` be subobjects of one object.
The asker notes that `(M' ⊓ N) ⊔ (M ⊓ N') ≤ (M' ⊔ (M ⊓ N')) ⊓ N` is clear and asks whether the
two subobjects are equal, that is, whether the obvious monomorphism between them is an
isomorphism (the step needed for an abelian categorical proof of the Zassenhaus lemma).

The statement below asserts that they are equal, for every abelian category and every such
quadruple of subobjects. Sums and intersections of subobjects are Mathlib's `⊔` and `⊓` on
`Subobject X` (the image of the induced map from the coproduct, and the pullback).

Provenance: no answer was posted when the page and its one comment were read on 2026-11-29 UTC.
The comment suggests using the Freyd-Mitchell embedding theorem; the statement below and its
proof are this submission's own.
-/

universe v u

namespace OMA.S_mo_173664

open CategoryTheory

theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C] (X : C) (M' M N' N : Subobject X),
    M' ≤ M → N' ≤ N → (M' ⊔ (M ⊓ N')) ⊓ N = (M' ⊓ N) ⊔ (M ⊓ N') := by
  sorry

end OMA.S_mo_173664
