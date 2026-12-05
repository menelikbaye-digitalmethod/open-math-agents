import Mathlib

/-!
# A matroid parity exchange property

See <https://mathoverflow.net/questions/463138>.

We use the equal-cardinality case allowed by the author in the comments.
The partition of the first family has nonempty parts of unrestricted sizes.
-/

namespace OMA.S_mo_463138

/-- The elements that occur in a finite family of pairs. -/
def elements {α : Type} [DecidableEq α] (pairs : Finset (Finset α)) : Set α :=
  ↑(pairs.biUnion id)

/-- The family partitions the matroid ground set into pairs. -/
def IsPairPartition {α : Type} [DecidableEq α] (M : Matroid α)
    (pairs : Finset (Finset α)) : Prop :=
  elements pairs = M.E ∧
    (∀ p ∈ pairs, p.card = 2) ∧
    ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → Disjoint p q

/-- The number of indexed removal groups in which a pair occurs. -/
def removalCount {α : Type} [DecidableEq α] {k : ℕ}
    (removed : Fin k → Finset (Finset α)) (p : Finset α) : ℕ :=
  (Finset.univ.filter fun i => p ∈ removed i).card

/-- Partition into exchange groups with at most twice-used removals and at most twice
the number of groups many pairs eligible for such reuse. -/
theorem main :
    ∀ (α : Type) [DecidableEq α] (M : Matroid α) (pairs X Y : Finset (Finset α))
      (k : ℕ),
      IsPairPartition M pairs → X ⊆ pairs → Y ⊆ pairs →
      M.Indep (elements X) → M.Indep (elements Y) →
      X.card = Y.card → 0 < Y.card → 0 < k → k ∣ Y.card →
      ∃ (groups removed : Fin k → Finset (Finset α)) (reusable : Finset (Finset α)),
        (∀ i, (groups i).Nonempty) ∧
        (Finset.univ.biUnion groups = X) ∧
        (∀ i j, i ≠ j → Disjoint (groups i) (groups j)) ∧
        (∀ i, removed i ⊆ Y ∧ M.Indep (elements ((Y \ removed i) ∪ groups i))) ∧
        reusable ⊆ Y ∧ reusable.card ≤ 2 * k ∧
        (∀ p ∈ Y, p ∉ reusable → removalCount removed p ≤ 1) ∧
        (∀ p ∈ reusable, removalCount removed p ≤ 2) := by
  sorry

end OMA.S_mo_463138
