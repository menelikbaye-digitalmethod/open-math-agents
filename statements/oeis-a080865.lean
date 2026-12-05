import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A080865: Symmetries of optimal Tammes packings on the unit sphere in ℝ³

Source: https://oeis.org/A080865
Credit: @speech115

The conjectured continuation covers 15 through 50 points and includes the known
case of 24 points. The symmetry group includes orientation-reversing isometries
(the tetrahedron, for example, has order 24 in the source). Chordal distance on
the unit sphere is strictly increasing in the angle between the two points.
-/

namespace OMA.S_oeis_a080865

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsPacking (n : ℕ) (P : Finset Space) : Prop :=
  P.card = n ∧ ∀ x ∈ P, ‖x‖ = 1

/-- Minimum chordal distance between distinct points (used only for at least 15 points). -/
noncomputable def separation (P : Finset Space) : ℝ :=
  sInf {d | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d = dist x y}

def IsOptimal (n : ℕ) (P : Finset Space) : Prop :=
  IsPacking n P ∧ ∀ Q : Finset Space, IsPacking n Q → separation Q ≤ separation P

/-- Cardinality of the full orthogonal stabilizer of the unordered packing. -/
noncomputable def symmetryOrder (P : Finset Space) : Cardinal :=
  Cardinal.mk {g : Space ≃ₗᵢ[ℝ] Space // g '' (P : Set Space) = P}

def orders : List ℕ :=
  [3, 16, 4, 2, 2, 12, 1, 1, 1, 24, 3, 2, 4, 1, 1, 6, 5, 6,
   3, 2, 1, 4, 2, 24, 1, 3, 1, 10, 1, 2, 1, 2, 1, 24, 2, 12]

/-- For each listed size, some optimal packing attains the indicated order,
and every optimal packing of that size has symmetry group of at most that order. -/
theorem main : ∀ i : Fin orders.length,
    IsGreatest {k : Cardinal | ∃ P, IsOptimal (15 + i.val) P ∧ symmetryOrder P = k}
      (orders.get i : Cardinal) := by
  sorry

end OMA.S_oeis_a080865
