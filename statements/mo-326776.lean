import Mathlib

/-!
# Bounding a shortest lattice vector from the orthogonal lattice

Source: https://mathoverflow.net/questions/326776
Credit: @NicholasWierenga

We ask for an explicit bound given the integer coordinates of a basis of
the orthogonal lattice. A primitive lattice is the integer lattice in its
rational span, equivalently equal to its double integral orthogonal
complement. For a nonzero primitive lattice, the square of the shortest
length is bounded in terms of the absolute entries in the supplied basis.
The bound is coarse and comes from pigeonholing the integral equations.

The question also permits arbitrary sublattices. A single fixed orthogonal
complement in dimension two is compatible with arbitrarily long shortest
vectors when primitivity is dropped.
-/

namespace OMA.S_mo_326776

open Set
open scoped BigOperators Matrix

/-- The vectors in the ambient integer lattice orthogonal to the sublattice. -/
def orthogonal {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    Submodule ℤ (Fin n → ℤ) where
  carrier := {v | ∀ w ∈ L, w ⬝ᵥ v = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := by
    intro x y hx hy w hw
    rw [dotProduct_add, hx w hw, hy w hw, add_zero]
  smul_mem' := by
    intro a x hx w hw
    rw [dotProduct_smul, hx w hw, smul_zero]

/-- Squared Euclidean length in the standard coordinates. -/
def squaredLength {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ j, (v j)^2

/-- Sum of the absolute entries in all supplied orthogonal vectors. -/
def entrySum {n r : ℕ} (B : Fin r → Fin n → ℤ) : ℕ :=
  ∑ i, ∑ j, (B i j).natAbs

def horizontalAxis : Submodule ℤ (Fin 2 → ℤ) :=
  Submodule.span ℤ ({![1, 0]} : Set (Fin 2 → ℤ))

theorem main :
    (∀ (n r : ℕ), r < n → ∀ (L : Submodule ℤ (Fin n → ℤ)),
      orthogonal (orthogonal L) = L →
      ∀ (B : Fin r → Fin n → ℤ),
        Submodule.span ℤ (Set.range B) = orthogonal L →
        ∃ v ∈ L, v ≠ 0 ∧
          squaredLength v ≤ (n : ℤ) * ((2 * (entrySum B : ℤ) + 1) ^ r)^2) ∧
    (∀ C : ℕ, ∃ L : Submodule ℤ (Fin 2 → ℤ),
      orthogonal L = orthogonal horizontalAxis ∧ L ≠ ⊥ ∧
      ∀ v ∈ L, v ≠ 0 → (C : ℤ)^2 < squaredLength v) := by
  sorry

end OMA.S_mo_326776
