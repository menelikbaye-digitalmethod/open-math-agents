import Mathlib

namespace OMA.S_mo_139580

def product {S : Type} [Semigroup S] (a : S) (tail : List S) : S :=
  tail.foldl (· * ·) a

theorem main :
    ∀ (S : Type) [Semigroup S] [Infinite S], (∃ x y : S, x * y ≠ y * x) →
      ∀ (k : ℕ) (color : S → Fin k), ∃ (A : Set S) (c : Fin k),
        A.Infinite ∧ ∀ (a : S) (tail : List S),
          (a :: tail).Nodup → (∀ b ∈ a :: tail, b ∈ A) → color (product a tail) = c := by sorry

end OMA.S_mo_139580
