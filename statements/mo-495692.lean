import Mathlib

open Matrix Filter Topology
open scoped ComplexOrder

namespace OMA.S_mo_495692

/-- The Loewner order on complex square matrices: `X ≼ Y` iff `Y - X` is positive
semidefinite. -/
def LoewnerLE {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (Y - X).PosSemidef

/-- Ando's set for the pair `(A, B)`: the Hermitian matrices `X` such that the block matrix
`[[A, X], [X, B]]` is positive semidefinite. -/
def AndoSet {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {X | X.IsHermitian ∧ (fromBlocks A X X B).PosSemidef}

/-- For positive definite `A, B`, the geometric mean `A # B` is the unique positive definite
solution `X` of the Riccati equation `X A⁻¹ X = B`; equivalently
`A # B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}`. -/
def IsPDGeomMean {m : ℕ} (A B X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  X.PosDef ∧ X * A⁻¹ * X = B

/-- Answer (yes): for complex positive semidefinite `A, B`, the geometric mean, defined as the
limit as `ε → 0⁺` of the geometric means of the regularized positive definite pair
`A + εI, B + εI`, exists, and it is given exactly by Ando's formula: it is the greatest element,
in the Loewner order, of the set of Hermitian `X` with `[[A, X], [X, B]]` positive
semidefinite. -/
theorem main :
    ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef),
     
    ∃ G : Matrix (Fin m) (Fin m) ℂ,
      G ∈ AndoSet A B ∧ (∀ X ∈ AndoSet A B, LoewnerLE X G) ∧
      (∀ ε : ℝ, 0 < ε → ∃ X, IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) X) ∧
      ∀ g : ℝ → Matrix (Fin m) (Fin m) ℂ,
        (∀ ε : ℝ, 0 < ε → IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) (g ε)) →
        Tendsto g (𝓝[>] 0) (𝓝 G) := by
  sorry

end OMA.S_mo_495692
