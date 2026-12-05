import Mathlib

namespace OMA.S_mo_339950

def SumsAreSquares (D : Type*) [DivisionRing D] : Prop :=
  ∀ l : List D, ∃ z : D, (l.map (fun x => x ^ 2)).sum = z ^ 2

theorem main :
    (∀ (K : Type*) [Field K], SumsAreSquares K ↔
      ∀ x : K, ∃ y : K, 1 + x ^ 2 = y ^ 2) ∧
    (∀ (D : Type*) [DivisionRing D], SumsAreSquares D ↔
      ∀ a : D, a ≠ 0 → ∀ x : D, ∃ y : D, a + x * a * x = y * a * y) := by sorry

end OMA.S_mo_339950
