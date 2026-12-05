import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
The O(X^(n-1)) bound proposed explicitly in Remark 1 of
https://mathoverflow.net/questions/291122/subgroups-of-mathbbzn-with-rotational-symmetries .
A rank-m lattice is counted once as an additive subgroup, irrespective of
its choice of integral basis.  A rotation may depend on the lattice.
-/
namespace OMA.S_mo_291122

def columnLattice {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℤ) :
    AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure (Set.range fun j : Fin m => fun i : Fin n => B i j)

def gram {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  B.transpose * B

/-- In a basis of the lattice, an actual orientation-preserving isometry
acts by an integral determinant-one matrix preserving the Gram matrix. -/
def Rotates {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ U : Matrix (Fin m) (Fin m) ℤ,
    U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * A * U = A

def admissible (n m : ℕ) (X : ℝ) : Set (AddSubgroup (Fin n → ℤ)) :=
  {L | ∃ B : Matrix (Fin n) (Fin m) ℤ, columnLattice B = L ∧
    0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧ Rotates (gram B)}

theorem main :
    ∀ n m : ℕ, 0 < m → m < n →
      ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
        (admissible n m X).Finite ∧ (Nat.card (admissible n m X) : ℝ) ≤ C * X ^ (n - 1) := by
  sorry

end OMA.S_mo_291122
