import Mathlib

namespace OMA.S_mo_229434

open Matrix Polynomial

def changeEdge {V : Type} [DecidableEq V] (A : Matrix V V ℤ) (u v : V) (t : ℤ) :
    Matrix V V ℤ := fun i j =>
  if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then A i j + t else A i j

/-- The two endpoint rows are replaced by unit rows to evaluate the complementary principal minor. -/
noncomputable def deletedMinor {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ[X]) (u v : V) :
    ℤ[X] := ((M.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).det

def edgeUpdate {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) (u v : V) : Prop :=
  let t : ℤ := if A u v = 0 then 1 else -1
  let M := A.charmatrix
  (changeEdge A u v t).charpoly =
    A.charpoly - C t * (M.adjugate u v + M.adjugate v u) - deletedMinor M u v

theorem main :
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm →
      (∀ i j, B i j = 0 ∨ B i j = 1) → ∀ i j : Fin n,
        edgeUpdate (Matrix.fromBlocks 0 B B.transpose 0) (Sum.inl i) (Sum.inr j)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (part : V → Fin m)
      (A : Matrix V V ℤ), A.IsSymm → (∀ i j, A i j = 0 ∨ A i j = 1) →
      (∀ i j, part i = part j → A i j = 0) → ∀ u v, part u ≠ part v → edgeUpdate A u v) := by
  sorry

end OMA.S_mo_229434
