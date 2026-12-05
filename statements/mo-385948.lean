import Mathlib

/-! Source: https://mathoverflow.net/questions/385948 -/

namespace OMA.S_mo_385948

def mixedColumns {n : ℕ} {R : Type} (A B : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j ∈ s then A i j else B i j

/-- The diagonal-pencil condition can be tested on matrices formed by taking each column from either input matrix. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (A B : Matrix (Fin n) (Fin n) (ZMod p)),
      IsUnit A.det → IsUnit B.det →
      ((∀ l m : Fin n → ZMod p, (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent = 0) ↔
      (∀ s : Finset (Fin n), (mixedColumns A B s).permanent = 0)) := by sorry

end OMA.S_mo_385948
