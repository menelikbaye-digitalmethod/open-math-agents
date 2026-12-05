import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
The signed analogue of Bapat's Laplacian permanent bound, asked in
MathOverflow 269925: https://mathoverflow.net/questions/269925
The degree and spanning tree count refer to the underlying unsigned graph.
-/

namespace OMA.S_mo_269925

noncomputable def signedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (sign : V → V → ℤ) : Matrix V V ℤ := by
  classical
  exact Matrix.of fun i j =>
    if i = j then ((Finset.univ.filter (G.Adj i)).card : ℤ)
    else if G.Adj i j then -sign i j else 0

theorem main : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (_ : G.Connected) (sign : V → V → ℤ),
    (∀ i j, G.Adj i j → sign i j = sign j i) →
    (∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) →
    (2 : ℤ) * ((Fintype.card V : ℤ) - 1) *
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} ≤
      (signedLaplacian G sign).permanent := by
  sorry

end OMA.S_mo_269925
