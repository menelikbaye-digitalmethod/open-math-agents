import Mathlib

/-!
# Countable direct limits of compact Hausdorff spaces: paracompactness and partitions of unity

Source: https://mathoverflow.net/questions/188642
Credit: @fabiengrilleau

The question calls a space *countably compactly generated* if it is a countable direct limit
of compact Hausdorff spaces, and asks whether such a space is paracompact and whether it has
partitions of unity.

This file states the answer for direct limits along injective bonding maps, the usual meaning
of the term (such spaces are also called k_omega spaces): `Y n` are compact Hausdorff spaces,
`g n : Y n → Y (n + 1)` are the continuous bonding maps, and `X` is the direct limit, with
maps `ι n : Y n → X` such that `ι (n + 1) ∘ g n = ι n`, every point of `X` lies in some
`ι n (Y n)`, every `ι n` is injective (equivalently, the bonding maps are injective and the
limit identifies nothing more), and `X` carries the final topology: a set is open as soon as
all its preimages are open. The statement says that such an `X` is Hausdorff, normal and
paracompact, and that every open cover of `X` has a subordinate partition of unity.

Injectivity cannot be dropped for partitions of unity. For instance, with `a k = 1/(k+3)` and
`b k = 1 - 1/(k+3)`, the spaces `[0,1]` with `a k` glued to `b k` for `k ≤ n` are compact
Hausdorff, and their direct limit is `[0,1]` with all these pairs glued. In that limit the
classes of `0` and `1` have no disjoint neighbourhoods, so no partition of unity is
subordinate to the open cover by the complements of these two points, although the limit is
compact.

No answer was posted when the page and its three comments were read on 2026-11-29 UTC. One
comment points to an unanswered copy on Mathematics Stack Exchange, and another one says that
the answer is yes if the limit is regular (Lindelöf plus regular gives paracompact). The
statement below and its proof are this submission's own.
-/

universe u v w

namespace OMA.S_mo_188642

/-- A direct limit of compact Hausdorff spaces along injective maps is Hausdorff, normal and
paracompact, and every open cover has a subordinate partition of unity. -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] (Y : ℕ → Type v) [∀ n, TopologicalSpace (Y n)]
    [∀ n, CompactSpace (Y n)] [∀ n, T2Space (Y n)] (g : ∀ n, Y n → Y (n + 1))
    (ι : ∀ n, Y n → X),
    (∀ n, Continuous (g n)) → (∀ n, Continuous (ι n)) → (∀ n, ι (n + 1) ∘ g n = ι n) →
    (∀ n, Function.Injective (ι n)) → ⋃ n, Set.range (ι n) = Set.univ →
    (∀ s : Set X, (∀ n, IsOpen (ι n ⁻¹' s)) → IsOpen s) →
    T2Space X ∧ NormalSpace X ∧ ParacompactSpace X ∧
      ∀ (κ : Type w) (U : κ → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = Set.univ →
        ∃ f : PartitionOfUnity κ X Set.univ, f.IsSubordinate U := by
  sorry

end OMA.S_mo_188642
