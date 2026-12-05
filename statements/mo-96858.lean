import Mathlib

/-!
# Complexity of equitable partitions

Source: https://mathoverflow.net/questions/96858
Credit: @zarnab222-dev

A partition of the vertex set of a finite simple graph is equitable if for any two vertices v, w
in the same cell, and any cell C, v and w have the same number of neighbours in C. The source
states: given any partition pi, there is a unique coarsest equitable partition finer than pi
(finer and coarser include equality). Stated here for every finite simple graph and every
partition pi of its vertices. Conventions: partitions are setoids on the vertex type, s <= t
means s is finer than t, and the cell of u is the set of x with s u x.
-/

namespace OMA.S_mo_96858

open Classical in
/-- Equitable partitions: vertices in a common cell have equally many neighbours in every cell. -/
noncomputable def Equitable {V : Type} [Fintype V] (G : SimpleGraph V) (s : Setoid V) : Prop :=
  ∀ v w : V, s v w → ∀ u : V,
    ((G.neighborFinset v).filter (fun x => s u x)).card =
      ((G.neighborFinset w).filter (fun x => s u x)).card

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (π : Setoid V),
    ∃! σ : Setoid V, Equitable G σ ∧ σ ≤ π ∧ ∀ τ : Setoid V, Equitable G τ → τ ≤ π → τ ≤ σ := by
  sorry

end OMA.S_mo_96858
