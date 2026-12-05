import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

namespace OMA.S_mo_282095

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Playing a vertex removes it and its neighbors from the available moves. -/
def afterMove (remaining : Finset V) (v : V) : Finset V :=
  (remaining.erase v).filter fun w => ¬ G.Adj v w

def available [Fintype V] (chosen : Finset V) : Finset V :=
  Finset.univ.filter fun w => w ∉ chosen ∧ ∀ v ∈ chosen, ¬ G.Adj v w

/-- In normal play a position wins when some legal move leaves a losing position. -/
def Winning (remaining : Finset V) : Prop :=
  ∃ v : remaining, ¬ Winning (afterMove G remaining v)
termination_by remaining.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem v.property)

def mex (values : Finset ℕ) : ℕ :=
  Nat.find (Infinite.exists_notMem_finset values)

/-- The Sprague-Grundy number of a Node-Kayles position. -/
def nimber (remaining : Finset V) : ℕ :=
  mex (remaining.attach.image fun (v : remaining) => nimber (afterMove G remaining v.val))
termination_by remaining.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem v.property)

theorem main :
    ∀ {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ (chosen : Finset V) (v : V), v ∈ available G chosen →
        available G (insert v chosen) = afterMove G (available G chosen) v) ∧
      ∀ chosen : Finset V, Winning G (available G chosen) ↔
        nimber G (available G chosen) ≠ 0 := by
  sorry

end OMA.S_mo_282095
