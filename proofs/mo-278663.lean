import OMAStatements.S_mo_278663
import Mathlib.Tactic.NormNum

/-!
A triangle with two pendant edges has edge expansion at least one.
The zero-sum vector (2, -2, 0, -1, 1) has energy 8 and squared norm 10.
-/

namespace OMA.P_mo_278663

open OMA.S_mo_278663

def edge (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

instance : DecidableRel edge := fun u v => by unfold edge; infer_instance

def graph : SimpleGraph (Fin 5) := SimpleGraph.fromRel edge

instance : DecidableRel graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel edge).Adj)

def testVector (v : Fin 5) : ℝ :=
  if v = 0 then 2 else if v = 1 then -2 else if v = 2 then 0 else if v = 3 then -1 else 1

theorem expansion : HasExpansionAtLeastOne graph := by
  unfold HasExpansionAtLeastOne
  decide +kernel

theorem zero_sum : (∑ v, testVector v) = 0 := by
  simp (discharger := decide) only [Fin.sum_univ_succ, testVector, if_pos, if_neg]
  norm_num

end OMA.P_mo_278663

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278663.main) := by
  intro h
  open OMA.P_mo_278663 in
    have hh := h (Fin 5) graph (by decide) expansion testVector zero_sum
    rw [SimpleGraph.lapMatrix_toLinearMap₂'] at hh
    simp (discharger := decide) only [Fin.sum_univ_succ, testVector, if_pos, if_neg] at hh
    norm_num at hh
