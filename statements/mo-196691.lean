import Mathlib

/-!
# The exact-size primitive nonnegative integral inverse eigenvalue problem

Source: https://mathoverflow.net/questions/196691
Credit: @strickvl

We classify every member of the author's family (X³−X−1)(X−1)^k and
give a complete coefficient criterion for every monic quadratic over ℤ.
Realizations use exactly the prescribed spectrum with multiplicity.
-/

namespace OMA.S_mo_196691

open Polynomial

/-- A realization imposes nonnegativity, primitivity and the entire characteristic polynomial. -/
def Realizes (k : ℕ) : Prop :=
  ∃ A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ,
    (∀ i j, 0 ≤ A i j) ∧
    (∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j) ∧
    A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k

/-- The full classification for the polynomial family in the question. -/
def ExampleClassification : Prop := ∀ k : ℕ, Realizes k ↔ k = 0

/-- A cycle certificate. The indices describe a permutation of the visited
vertices. A single simple nontrivial directed cycle is one possible certificate. -/
def ShortCycle {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → Fin n) (σ : Equiv.Perm (Fin m)),
    (∀ i, w i ≠ w (σ i)) ∧
    (∀ i, 0 < A (w i) (w (σ i))) ∧
    0 < (Finset.univ.filter fun i => 0 < A (w i) (w i)).card ∧
    (Finset.univ.filter fun i => ¬ 0 < A (w i) (w i)).card ≤ 3

/-- A coefficient criterion for all monic quadratics in the original question. -/
def QuadraticClassification : Prop := ∀ T D : ℤ,
  (∃ A : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j, 0 ≤ A i j) ∧
    (∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j) ∧
    A.charpoly = X^2 - C T * X + C D) ↔ 1 ≤ T ∧ D < T/2 * (T-T/2)

theorem main : ExampleClassification ∧ QuadraticClassification := by
  sorry

end OMA.S_mo_196691
