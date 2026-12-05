import Mathlib

/-!
# Biproducts and cancellation in the category of semiring matrices

Source: https://mathoverflow.net/questions/258427

The question asks which properties of finite-dimensional vector spaces
survive for matrices over semirings. Finite direct sums still provide both
products and coproducts, and the cyclic trace identity still holds over a
commutative semiring. Over the natural numbers, multiplication by 2 in
dimension one is monic and epic but has no inverse.
-/

open Matrix

namespace OMA.S_mo_258427

def compose {R I J K : Type} [Semiring R] [Fintype J]
    (A : Matrix I J R) (B : Matrix J K R) : Matrix I K R :=
  Matrix.of fun i k => Finset.univ.sum fun j => A i j * B j k

theorem main :
    (∀ (R : Type) [Semiring R] (m n k : ℕ),
      (∀ (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin n) (Fin k) R),
        ∃! C : Matrix (Fin m ⊕ Fin n) (Fin k) R,
          compose (fromCols (1 : Matrix (Fin m) (Fin m) R) 0) C = A ∧
          compose (fromCols 0 (1 : Matrix (Fin n) (Fin n) R)) C = B) ∧
      (∀ (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin k) (Fin n) R),
        ∃! C : Matrix (Fin k) (Fin m ⊕ Fin n) R,
          compose C (fromRows (1 : Matrix (Fin m) (Fin m) R) 0) = A ∧
          compose C (fromRows 0 (1 : Matrix (Fin n) (Fin n) R)) = B)) ∧
    (∀ (R : Type) [CommSemiring R] (m n : ℕ)
      (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R),
      trace (A * B) = trace (B * A)) ∧
    (∃ T : Matrix (Fin 1) (Fin 1) ℕ,
      (∀ (n : ℕ) (A B : Matrix (Fin 1) (Fin n) ℕ), T * A = T * B → A = B) ∧
      (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin 1) ℕ), A * T = B * T → A = B) ∧
      ¬ ∃ U : Matrix (Fin 1) (Fin 1) ℕ, U * T = 1 ∧ T * U = 1) := by
  sorry

end OMA.S_mo_258427
