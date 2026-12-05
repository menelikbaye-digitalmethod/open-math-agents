import Mathlib

/-! # Differential operators and rules Ore polynomial
https://mathoverflow.net/questions/300428

Use the natural action of a differential field's operators on the field (e.g. meromorphic functions of time). A coefficient in an operator expression acts by multiplication, whereas an argument of an operator is a field element. -/
namespace OMA.S_mo_300428

/-- Multiplication operator associated to a coefficient. -/
def mult {K : Type*} [Field K] (a : K) : K → K := (a * ·)

/-- Action of a matrix of scalar operators on a column of arguments. -/
def act {K : Type*} [Field K] {n : ℕ} (P : Matrix (Fin n) (Fin n) (K → K))
    (x : Fin n → K) (i : Fin n) : K := ∑ j, P i j (x j)

/-- Matrix of operators `D I - A` in the natural representation. -/
def systemOp {K : Type*} [Field K] {n : ℕ} (D : K → K) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (K → K) := fun i j => (if j = i then D else 0) - mult (A i j)

theorem main : ∀ {K : Type*} [Field K] [Algebra ℝ K] (D : Derivation ℝ K K),
    (∀ a : K, (D ∘ mult a) - (mult a ∘ D) = mult (D a)) ∧
    (∀ a : K, (D ∘ mult a) 1 = D a ∧ (mult a ∘ D) 1 = 0) ∧
    (∀ a : K, D a ≠ 0 → mult (D a) ≠ mult a ∘ D) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K),
      act (systemOp D A) x = 0 ↔ (fun i => D (x i)) = A.mulVec x) := by sorry

end OMA.S_mo_300428
