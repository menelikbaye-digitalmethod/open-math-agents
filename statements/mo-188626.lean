import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Equality of all outgoing walk-count vectors

Source: cubic lettuce, https://mathoverflow.net/questions/188626.

The cyclic submodule gives an exact condition for equality of every iterate.
The ten-vertex witness has equal walk-count vectors but no common equitable
partition with matching quotients and cell sizes. Its edge between degrees
four and two is visible to color refinement, and is absent in the other graph.
-/

namespace OMA.S_mo_188626

open Matrix

def walkSpan {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (v : V → R) : Submodule R (V → R) :=
  Submodule.span R (Set.range (fun k : ℕ => A ^ k *ᵥ v))

def simpleAdjacency (A : Matrix (Fin 10) (Fin 10) ℤ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
    ∀ i j, A i j = 0 ∨ A i j = 1

def degree (A : Matrix (Fin 10) (Fin 10) ℤ) (i : Fin 10) : ℤ :=
  (A *ᵥ fun _ => 1) i

theorem main :
    (∀ (V R : Type) [Fintype V] [DecidableEq V] [CommRing R]
      (A B : Matrix V V R) (v : V → R),
        (∀ k : ℕ, A ^ k *ᵥ v = B ^ k *ᵥ v) ↔
          (∀ w ∈ walkSpan A v, A *ᵥ w = B *ᵥ w)) ∧
    ∃ A B : Matrix (Fin 10) (Fin 10) ℤ, simpleAdjacency A ∧ simpleAdjacency B ∧
      (∀ k : ℕ, A ^ k *ᵥ (fun _ => 1) = B ^ k *ᵥ (fun _ => 1)) ∧
      (∃ i j, A i j = 1 ∧ degree A i = 4 ∧ degree A j = 2) ∧
      (∀ i j, B i j = 1 → ¬(degree B i = 4 ∧ degree B j = 2)) := by
  sorry

end OMA.S_mo_188626
