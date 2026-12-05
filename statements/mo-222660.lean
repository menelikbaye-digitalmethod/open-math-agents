import Mathlib

/-! Symmetric sub-simplicial sets of the nerve of ℕ
https://mathoverflow.net/questions/222660
-/
namespace OMA.S_mo_222660

def Closed (C : List ℕ → Prop) : Prop :=
  (∀ a b, C (a ++ b) → C (a ++ 0 :: b)) ∧
  (∀ a x y b, C (a ++ x :: y :: b) → C (a ++ (x+y) :: b)) ∧
  (∀ a x, C (a ++ [x]) → C a) ∧
  (∀ x a, C (x :: a) → C a) ∧
  (∀ (l m : List ℕ), l.Perm m → C l → C m) ∧
  (∀ (u v w : List ℕ), u.sum = v.sum → C (u ++ w) → C (v ++ w))

theorem main : ∀ C : List ℕ → Prop, Closed C ↔
    (∀ l, C l) ∨ ∃ n : ℕ, ∀ l, C l ↔ l.sum < n := by sorry
end OMA.S_mo_222660
