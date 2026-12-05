import OMAStatements.S_mo_210576
import Mathlib

/-!
# Reduction of MathOverflow 210576 (P_3-factors of 3-connected cubic graphs)

If a graph on `3m` vertices has a Hamiltonian path `v_0 - v_1 - ... - v_{3m-1}`, cutting it into
the consecutive triples `v_{3j} - v_{3j+1} - v_{3j+2}` gives a `P_3`-factor. `H1` is this case
(for any graph). `H2` is the remaining case of the question: 3-regular, 3-connected graphs on
`3k` vertices with no Hamiltonian path, such as the non-Hamiltonian 3-connected cubic graphs of
Tutte type. It is open.

A Hamiltonian path is stated with natural-number indices: `f i` for `i < |V|` lists every vertex
exactly once, and consecutive vertices are adjacent.
-/

namespace OMA.R_mo_210576_R1

open OMA.S_mo_210576

/-- A graph on `3m` vertices with a Hamiltonian path has a `P_3`-factor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ∣ Fintype.card V →
    (∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    HasP3Factor G

/-- The open case: cubic 3-connected graphs on `3k` vertices without a Hamiltonian path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    HasP3Factor G

theorem main : H1 → H2 → type_of% @OMA.S_mo_210576.main := by
  intro h1 h2 V _ _ G _ hreg hcon hdiv
  by_cases h : ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))
  · exact h1 V G hdiv h
  · exact h2 V G hreg hcon hdiv h

end OMA.R_mo_210576_R1
