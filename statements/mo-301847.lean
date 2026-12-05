import Mathlib

/-!
# Does geometric realization commute with passing to the compactly generated topology?

Source: https://mathoverflow.net/questions/301847
Credit: @lucataco

The question has a main part and a general part. The main part asks, for a simplicial
topological space `X`, whether the identity map `|kX| → k|X|` is a homeomorphism, where `k`
replaces a topology by the associated compactly generated topology (as in Strickland's notes)
and `|-|` is geometric realization. The asker then writes: here is a more general question:
if `X` is a topological space and `∼` is an equivalence relation on `X`, then `(kX)/∼` is
compactly generated and the identity map `(kX)/∼ → k(X/∼)` is continuous. Is this map always
a homeomorphism?

Status on the page: no answer. In the comments the asker says he guesses that the general
question has a negative answer.

What `main` states: the affirmative answer to the general question, which is the second
question the asker poses explicitly. The main question about geometric realizations of
simplicial spaces is NOT stated here.
* `k` is Mathlib's `TopologicalSpace.compactlyGenerated`: the topology coinduced by all maps
  from compact Hausdorff spaces that are continuous for the original topology (the k-ification
  of Strickland's notes, without any weak Hausdorff condition). The compact Hausdorff test
  spaces are taken in the same universe as `X`, as in Mathlib's `CompactlyGeneratedSpace`.
* `X/∼` is `Quotient r` for a setoid `r`, with the quotient topology
  (`TopologicalSpace.coinduced (Quotient.mk r)`).
* Since both sides are topologies on the same set `X/∼`, the identity map is a
  homeomorphism exactly when the two topologies are equal, and that equality is what `main`
  states, for every space `X` and every equivalence relation (no closedness assumption, as in
  the question).
-/

namespace OMA.S_mo_301847

universe u

theorem main : ∀ (X : Type u) (t : TopologicalSpace X) (r : Setoid X),
    TopologicalSpace.coinduced (Quotient.mk r) (TopologicalSpace.compactlyGenerated.{u} X) =
      @TopologicalSpace.compactlyGenerated.{u} (Quotient r)
        (TopologicalSpace.coinduced (Quotient.mk r) t) := by
  sorry

end OMA.S_mo_301847
