import Mathlib

/-!
# Maximal connected subtopologies

Source: https://mathoverflow.net/questions/316767
Credit: @pankajarm

What is stated: the answer to the question is no in general. It is NOT true that every
topological space (X, tau) has a connected topology tau_c contained in tau that is maximal among
the connected topologies contained in tau (that is, such that every connected topology tau_c'
with tau_c contained in tau_c' contained in tau equals tau_c).
Reading choices: Mathlib orders topologies by fineness reversed: `t ≤ t'` means every `t'`-open
set is `t`-open. So `tau_c ⊆ tau` (fewer open sets) is written `τ ≤ τc`, and
`tau_c ⊆ tau_c' ⊆ tau` is `τ ≤ τ'` and `τ' ≤ τc`. Connected is read as `PreconnectedSpace` (no
proper nonempty clopen subset; the empty space counts as connected), so that the empty type does
not refute the universal claim for a trivial reason; on a nonempty set this is the usual notion.
The claim is refuted already for X in `Type` (the counterexample is countable).
Asks left out: none (the question is the single yes/no question for an arbitrary space).
How it is settled: refuted in the proof file by X = two disjoint copies of the naturals, with open
sets the sets that are an initial segment (possibly empty or everything) on each copy. A connected
subtopology misses one of the two copies as an open set, the initial segments of that copy which
it contains are then bounded, and adding the next initial segment gives a strictly larger
connected subtopology.
-/

namespace OMA.S_mo_316767

theorem main : ¬ ∀ (X : Type) (τ : TopologicalSpace X),
    ∃ τc : TopologicalSpace X, τ ≤ τc ∧ @PreconnectedSpace X τc ∧
      ∀ τ' : TopologicalSpace X, τ ≤ τ' → τ' ≤ τc → @PreconnectedSpace X τ' → τ' = τc := by sorry

end OMA.S_mo_316767
