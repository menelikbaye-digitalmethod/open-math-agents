import Mathlib
/-! # Tensor Functors and Representations of Wild Quivers
https://mathoverflow.net/questions/269926 -/
namespace OMA.S_mo_269926
open scoped BigOperators
variable (K : Type*) [Field K]
abbrev R := FreeAlgebra K (Fin 2)
abbrev X (n : ℕ) := Fin n → K
variable {K}
-- Right action, written with the vector first.
def act {n : ℕ} [Module (R K)ᵐᵒᵖ (X K n)] (x : X K n) (r : R K) := MulOpposite.op r • x
-- Canonical balanced pairing in free coordinates.
def pair {n d : ℕ} [Module (R K)ᵐᵒᵖ (X K n)] (x : X K n) (m : Fin d → R K) : Fin d → X K n := fun j => act x (m j)
def basis {d : ℕ} (j : Fin d) : Fin d → R K := Pi.single j 1
-- A balanced K-bilinear map out of the factors.
structure Balanced (n d : ℕ) [Module (R K)ᵐᵒᵖ (X K n)] (Y : Type*) [AddCommGroup Y] [Module K Y] where
  map : X K n →ₗ[K] (Fin d → R K) →ₗ[K] Y
  bal : ∀ x r m, map (act x r) m = map x (r • m)
-- Universal property at each vertex and coordinate formula for every arrow.
theorem main : ∀ (K : Type*) [Field K] (n : ℕ) [Module (R K)ᵐᵒᵖ (X K n)] [IsScalarTower K (R K)ᵐᵒᵖ (X K n)],
  (∀ (d : ℕ) (Y : Type*) [AddCommGroup Y] [Module K Y] (b : Balanced (K := K) n d Y), ∃! f : (Fin d → X K n) →ₗ[K] Y, ∀ x m, f (pair x m) = b.map x m) ∧
  (∀ (s t : ℕ) (a : (Fin s → R K) →ₗ[R K] (Fin t → R K)) (x : X K n) (m : Fin s → R K) (i : Fin t), pair x (a m) i = ∑ j, act (pair x m j) (a (basis j) i)) := by sorry
end OMA.S_mo_269926
