import Mathlib

namespace OMA.S_arxiv_2212_06248

def InUnitCube {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/--
Joshua Evan Greene and Brendan Owens, *Alternating Links, Rational Balls,
and Cube Tilings*, Proposition 2.1 (https://arxiv.org/abs/2212.06248).

A sublattice meets every translated unit cube exactly when all of
its cosets do, or equivalently when the origin's unit cube contains
a representative of every coset.
-/
theorem main : ∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)),
    ((∀ x : Fin n → ℤ, ∃ u : Fin n → ℤ, InUnitCube u ∧ x + u ∈ L) ↔
      (∀ y x : Fin n → ℤ, ∃ u : Fin n → ℤ, InUnitCube u ∧ x + u - y ∈ L)) ∧
    ((∀ y x : Fin n → ℤ, ∃ u : Fin n → ℤ, InUnitCube u ∧ x + u - y ∈ L) ↔
      (∀ y : Fin n → ℤ, ∃ u : Fin n → ℤ, InUnitCube u ∧ u - y ∈ L)) := by sorry

end OMA.S_arxiv_2212_06248
