import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace OMA.S_mo_354736

open scoped BigOperators

abbrev Vectors (n : ℕ) := Fin n → ℝ

abbrev BilinearProduct (n : ℕ) :=
  Vectors n →ₗ[ℝ] (Vectors n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)

noncomputable def frobeniusSquared {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j) ^ 2

/-- A skew matrix represents the output bivector. The two zero products
express vanishing left contractions with the input vectors. -/
def IsBivectorCrossProduct {n : ℕ} (B : BilinearProduct n) : Prop :=
  ∀ x y : Vectors n,
    let M := B x y
    M.transpose = -M ∧ M.mulVec x = 0 ∧ M.mulVec y = 0 ∧
      frobeniusSquared M = dotProduct x x * dotProduct y y - (dotProduct x y) ^ 2

/-- MathOverflow 354736 asks for existence in some dimension at least nine. -/
theorem main :
    ∃ n : ℕ, 9 ≤ n ∧ ∃ B : BilinearProduct n, IsBivectorCrossProduct B := by
  sorry

end OMA.S_mo_354736
