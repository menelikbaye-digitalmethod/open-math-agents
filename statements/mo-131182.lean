import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# A clique reduction to maximizing satisfied inequalities on the unit sphere

Source: https://mathoverflow.net/questions/131182

For a graph on V and a target clique size k, place one real coordinate at
each vertex and one unconstrained slack coordinate. Give a point credit for
each vertex coordinate at least 1/(k+1). For each pair of distinct nonadjacent
vertices, give |V|+1 copies of the linear inequality that their coordinate
sum is at most 1/(k+1).

The target score forces every nonedge constraint to be satisfied, and then
forces at least k vertex credits. Conversely a clique of size k gives a point
with all its vertex coordinates at the threshold and the others zero. The
slack coordinate raises its squared norm to one. Coefficients are rational
and the number of inequalities is polynomial in the graph size.
-/

namespace OMA.S_mo_131182

noncomputable def threshold (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

noncomputable def selected {V : Type*} [Fintype V]
    (k : ℕ) (z : Option V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun i => threshold k ≤ z (some i))

noncomputable def nonedges {V : Type*} [Fintype V] (adj : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => e.1 ≠ e.2 ∧ ¬ adj e.1 e.2)

noncomputable def avoided {V : Type*} [Fintype V] (adj : V → V → Prop)
    (k : ℕ) (z : Option V → ℝ) : Finset (V × V) := by
  classical
  exact (nonedges adj).filter (fun e => z (some e.1) + z (some e.2) ≤ threshold k)

noncomputable def score {V : Type*} [Fintype V] (adj : V → V → Prop)
    (k : ℕ) (z : Option V → ℝ) : ℕ :=
  (selected k z).card + (Fintype.card V + 1) * (avoided adj k z).card

noncomputable def inequalityCount {V : Type*} [Fintype V] (adj : V → V → Prop) : ℕ :=
  Fintype.card V + (Fintype.card V + 1) * (nonedges adj).card

def Clique {V : Type*} (adj : V → V → Prop) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → adj i j

theorem main : ∀ {V : Type*} [Fintype V] (adj : V → V → Prop) (k : ℕ),
    inequalityCount adj ≤
        Fintype.card V + (Fintype.card V + 1) * (Fintype.card V * Fintype.card V) ∧
    ((∃ z : Option V → ℝ, (∑ i, (z i) ^ 2) = 1 ∧
      k + (Fintype.card V + 1) * (nonedges adj).card ≤ score adj k z) ↔
    (∃ s : Finset V, s.card = k ∧ Clique adj s)) := by
  sorry

end OMA.S_mo_131182
