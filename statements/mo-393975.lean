import Mathlib

open scoped BigOperators

namespace OMA.S_mo_393975

abbrev M (n : ℕ) := Fin (n - 1) → ℕ

def weightSum (n : ℕ) (x : M n) : ℕ :=
  ∑ i : Fin (n - 1), (i.val + 1) * x i

def InS (n : ℕ) (x : M n) : Prop :=
  Nat.ModEq n (weightSum n x) 0

def Irred (n : ℕ) (x : M n) : Prop :=
  InS n x ∧ x ≠ 0 ∧
    ∀ y z : M n, InS n y → InS n z → x = y + z → y = 0 ∨ z = 0

def MinimalZeroSum (n : ℕ) (x : M n) : Prop :=
  InS n x ∧ x ≠ 0 ∧
    ∀ y : M n, InS n y → y ≠ 0 → y ≠ x → ¬ y ≤ x

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∀ x : M n, InS n x →
        ∃ l : List (M n), (∀ y ∈ l, Irred n y) ∧ l.sum = x) ∧
      (∀ x : M n, Irred n x ↔ MinimalZeroSum n x) ∧
      Set.Finite {x : M n | Irred n x} := by
  sorry

end OMA.S_mo_393975
