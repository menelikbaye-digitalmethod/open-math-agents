import Mathlib

namespace OMA.S_mo_446259

/-- Relabel the elements by their positions in one fixed permutation.
Here `p` lists positions in the other permutations and `before p` is
the intersection of their orders with the fixed permutation's order. -/
def before {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (u v : Fin n) : Prop :=
  u < v ∧ ∀ q ∈ p, q u < q v

instance {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (u v : Fin n) :
    Decidable (before p u v) :=
  inferInstanceAs (Decidable (u < v ∧ ∀ q ∈ p, q u < q v))

/-- The longest-chain recurrence in the acyclic graph of common precedences.
The values can be filled in increasing position, recording a maximizing
predecessor to reconstruct the chain. A chain is listed in reverse order. -/
theorem main : ∀ (n : ℕ) (p : Finset (Equiv.Perm (Fin n))),
    ∃ len : Fin n → ℕ,
      (∀ v, len v = 1 + (Finset.univ.filter (fun u => before p u v)).sup len) ∧
      (∃ s : List (Fin n), s.Pairwise (fun v u => before p u v) ∧
        s.length = Finset.univ.sup len ∧
        ∀ t : List (Fin n), t.Pairwise (fun v u => before p u v) → t.length ≤ s.length) := by
  sorry

end OMA.S_mo_446259
