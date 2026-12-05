import Mathlib

/-!
# Hamiltonian matroids with a shared dual Hamiltonian circuit

Source: https://mathoverflow.net/questions/149684
Credit: @harryxo

The edited question asks for a characterization of matroids that share a Hamiltonian circuit
with their dual. A Hamiltonian circuit is a circuit obtained by adding one outside element
to a basis.

`main` gives a criterion using only bases of the original matroid. There must be a nonempty
subset of the ground set such that moving any one of its elements to its complement gives
two bases. A disproof would give a matroid for which the criterion and the shared-circuit
property differ.

Formalization notes
* A circuit obtained by adding one element to a basis is equivalently a spanning circuit.
  Deleting any element from a circuit gives a basis of that circuit.
* `M✶` is the matroid dual and `M.E` is the ground set. The complement is relative to
  `M.E`, since the ambient type may contain elements outside the matroid.
* The requirement of a shared circuit uses a single set `C` for both matroids. The
  characterization uses their common ground set and applies also to infinite matroids.
-/

open Set
open scoped Matroid

namespace OMA.S_mo_149684

theorem main : ∀ {α : Type*} (M : Matroid α),
    (∃ C : Set α, M.IsCircuit C ∧ M.Spanning C ∧ M✶.IsCircuit C ∧ M✶.Spanning C) ↔
    (∃ C : Set α, C.Nonempty ∧ C ⊆ M.E ∧
      ∀ e ∈ C, M.IsBase (C \ {e}) ∧ M.IsBase (insert e (M.E \ C))) := by
  sorry

end OMA.S_mo_149684
