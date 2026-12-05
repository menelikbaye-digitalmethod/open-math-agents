import Mathlib

open Matrix

namespace OMA.S_mo_453430

def intVector {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ :=
  fun i => v i

def intMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  M.map (Int.castRingHom ℚ)

def imageLattice {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Set (Fin n → ℚ) :=
  Set.range fun v : Fin n → ℤ => M *ᵥ intVector v

def sumLattice {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) : Set (Fin n → ℚ) :=
  {v | ∃ x y : Fin n → ℤ, v = Q *ᵥ intVector x + Q⁻¹ *ᵥ intVector y}

-- Source https://mathoverflow.net/questions/453430 (ghc1997).
-- The two images of the integer lattice are additive subgroups, so their sum
-- is their joint integer span. The image of the product is its column span.
theorem main :
    ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ), Q.det ≠ 0 →
        ∃ M N : Matrix (Fin n) (Fin n) ℤ,
          M.det ≠ 0 ∧ N.det ≠ 0 ∧
          Q = intMatrix M * (intMatrix N)⁻¹ ∧
          sumLattice Q = imageLattice ((intMatrix M)⁻¹ * (intMatrix N)⁻¹) := by sorry

end OMA.S_mo_453430
