import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Bounds.Basic

/-!
# Independence number of the 560-vertex generalized Kneser graph

Source: Maryam, https://mathoverflow.net/questions/231319 (CC BY-SA 3.0).
The number 222 is the proposed answer to the source's exact-value question.
-/

namespace OMA.S_mo_231319

abbrev Vertex := Finset (Fin 8) × Finset (Fin 8)

def valid (v : Vertex) : Prop :=
  v.1.card = 3 ∧ v.2.card = 2 ∧ Disjoint v.1 v.2

def adjacent (v w : Vertex) : Prop :=
  (v.1 = w.1 ∧ Disjoint v.2 w.2) ∨ (v.2 = w.2 ∧ Disjoint v.1 w.1)

def independent (S : Finset Vertex) : Prop :=
  (∀ v ∈ S, valid v) ∧ (↑S : Set Vertex).Pairwise (fun v w => ¬ adjacent v w)

theorem main : IsGreatest {n : ℕ | ∃ S : Finset Vertex, independent S ∧ S.card = n} 222 := by
  sorry

end OMA.S_mo_231319
