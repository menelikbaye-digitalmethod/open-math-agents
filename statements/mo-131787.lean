import Mathlib

/-!
# The LCA closure of k vertices of a rooted tree has at most 2k - 1 vertices

Source: https://mathoverflow.net/questions/131787
Credit: @zarnab222-dev

The asker starts from k vertices of a rooted tree and repeatedly applies the lowest common
ancestor operator, and states: In this way we construct a tree that contains the k original
vertices and has at most 2k-1 vertices in total (easy to see). This file states that bound.
A finite rooted tree is encoded by its ancestor order: a finite type with a meet-semilattice
structure (x <= y means x is an ancestor of y, the meet is the lowest common ancestor) in
which the ancestors of every vertex form a chain. One LCA round adds to a vertex set T all
meets of pairs from T; the claim is that every number m of rounds, started from a nonempty
set S of k vertices, yields at most 2k - 1 vertices.
-/

namespace OMA.S_mo_131787

/-- One round of the LCA operator: add the lowest common ancestor of every pair. -/
def lcaStep {α : Type} [SemilatticeInf α] [DecidableEq α] (T : Finset α) : Finset α :=
  T ∪ (T ×ˢ T).image fun p => p.1 ⊓ p.2

theorem main : ∀ (α : Type) [Fintype α] [DecidableEq α] [SemilatticeInf α],
    (∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) →
    ∀ S : Finset α, S.Nonempty → ∀ m : ℕ, (lcaStep^[m] S).card ≤ 2 * S.card - 1 := by
  sorry

end OMA.S_mo_131787
