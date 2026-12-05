import Mathlib

/-!
# Quasi-compact spaces that are not quotients of compact Hausdorff spaces

Source: https://mathoverflow.net/questions/327801

Question (MathOverflow 327801). Every quotient of a compact Hausdorff space is quasi-compact
(compact, with no separation axiom assumed). The asker asks whether the converse holds: is
every quasi-compact topological space a quotient of some compact Hausdorff space, or is there
a quasi-compact space that is not such a quotient? In the comments the asker confirms that
quotient has its usual meaning: the image of a quotient map.

`main` states that such a space exists: there is a quasi-compact space `X` such that no map
from a compact Hausdorff space onto `X` is a quotient map.

Conventions:
* Quasi-compact is Mathlib's `CompactSpace`; no separation axiom is assumed on `X`.
* Compact Hausdorff is `CompactSpace K` together with `T2Space K`.
* `X` is a quotient of `K` when some `q : K → X` satisfies `Topology.IsQuotientMap q`
  (surjective, and a set is open in `X` exactly when its preimage is open in `K`).
* The space `X` lives in `Type`, while the compact Hausdorff spaces `K` range over an arbitrary
  universe `u`, so every compact Hausdorff space is covered.
-/

namespace OMA.S_mo_327801

universe u

/-- There is a quasi-compact space that is not a quotient of any compact Hausdorff space. -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧
      ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (q : K → X),
        ¬ Topology.IsQuotientMap q := by
  sorry

end OMA.S_mo_327801
