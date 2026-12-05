import Mathlib

/-!
# Number of tree walks of bounded degree

Source: https://mathoverflow.net/questions/345080

A tree walk of length `2 * k` with maximal degree at most `d` is a closed walk
of length `2 * k` on a finite tree whose vertex set is precisely the set of
vertices visited by the walk (its support), where every vertex has degree at
most `d`. Two tree walks are identified if there is a graph isomorphism between
their support trees mapping one walk to the other. The number of isomorphism
classes of such tree walks is finite and bounded above by `Nat.choose (2 * k) k * d ^ k`,
hence by `(4 * d) ^ k` and by `(4 * max d (Real.log k)) ^ k`.
-/

namespace OMA.S_mo_345080

/-- A closed walk of length `2 * k` on a finite tree whose vertex set is precisely
the vertices visited by the walk (its support), with maximal degree at most `d`. -/
structure TreeWalk (k d : ℕ) where
  n : Fin (2 * k + 2)
  T : SimpleGraph (Fin n.val)
  isTree : T.IsTree
  root : Fin n.val
  walk : T.Walk root root
  length_eq : walk.length = 2 * k
  support_surj : ∀ v : Fin n.val, v ∈ walk.support
  max_deg : ∀ v : Fin n.val, (T.neighborSet v).ncard ≤ d

/-- Two tree walks are equivalent if there is a graph isomorphism between their
support trees carrying one walk to the other. -/
def TreeWalkEquiv {k d : ℕ} (w₁ w₂ : TreeWalk k d) : Prop :=
  ∃ e : w₁.T ≃g w₂.T, w₁.walk.support.map e = w₂.walk.support

/-- The equivalence relation of tree-isomorphic walks on their supports. -/
def treeWalkSetoid (k d : ℕ) : Setoid (TreeWalk k d) where
  r := TreeWalkEquiv
  iseqv :=
    ⟨fun w => ⟨SimpleGraph.Iso.refl, List.map_id _⟩,
     fun ⟨e, he⟩ => ⟨e.symm, by
       rw [← he, List.map_map]
       simp [Function.comp_def]⟩,
     fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, by
       rw [← h₂, ← h₁, List.map_map]
       rfl⟩⟩

theorem main :
    ∀ (k d : ℕ),
      Finite (Quotient (treeWalkSetoid k d)) ∧
      Nat.card (Quotient (treeWalkSetoid k d)) ≤ Nat.choose (2 * k) k * d ^ k ∧
      Nat.card (Quotient (treeWalkSetoid k d)) ≤ (4 * d) ^ k ∧
      (Nat.card (Quotient (treeWalkSetoid k d)) : ℝ) ≤
        (4 * max (d : ℝ) (Real.log k)) ^ k := by
  sorry

end OMA.S_mo_345080
