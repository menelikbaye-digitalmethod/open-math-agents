import Mathlib

/-! # A Poisson structure induced by double Poisson bracket
https://mathoverflow.net/questions/393370

On invertible matrices the cubic tensor is the linear Lie-Poisson tensor in inverse coordinates. Trace-dual to the coordinate ij is the matrix unit ji. The tangent and trace-cotangent maps of inversion are both H ↦ -YHY (Y the inverse).
-/
namespace OMA.S_mo_393370

abbrev Mat (k : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) k

def cubic {k : Type*} [Field k] {n : ℕ} (X A : Mat k n) : Mat k n :=
  X * X * A * X - X * A * (X * X)

def invDiff {k : Type*} [Field k] {n : ℕ} (Y H : Mat k n) : Mat k n :=
  -(Y * H * Y)

theorem main : ∀ {k : Type*} [Field k] [CharZero k] {n : ℕ} (_ : 0 < n)
    (X : Mat k n),
    (∀ i j a b : Fin n, cubic X (Matrix.single j i 1) a b =
      ∑ r, (X a r * X r j * X i b - X a j * X i r * X r b)) ∧
    (∀ Y : Mat k n, X * Y = 1 → Y * X = 1 → ∀ A : Mat k n,
      invDiff Y (cubic X (invDiff Y A)) = A * Y - Y * A) := by sorry

end OMA.S_mo_393370
