import Mathlib

namespace OMA.S_oeis_a401524

def v₂ (n : ℕ) : ℕ := padicValNat 2 n

/-- The closed formula for A400826, on its domain n ≥ 1. -/
def value (n : ℕ) : ℕ :=
  if n = 1 then 0
  else if n % 2 = 1 then 1 + v₂ (n + 1) % 2
  else if n = 2 ^ v₂ n then v₂ n % 2
  else 1 - v₂ n % 2

def mexOne (x : ℕ) : ℕ := if x = 0 then 1 else 0

def mexTwo (x y : ℕ) : ℕ :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

/-- A401524 counts the distinct blocks of length n with start index ≥ 1. -/
def factors (n : ℕ) : Set (Fin n → ℕ) :=
  Set.range fun start : ℕ => fun i : Fin n => value (start + 1 + i)

noncomputable def a (n : ℕ) : ℕ := (factors n).ncard

/-- The closed formula obeys the move equations on the whole positive
domain. Its block count is therefore defined independently of Collatz
termination. -/
theorem main :
    value 1 = 0 ∧
    (∀ n : ℕ, 0 < n → value (2 * n) = mexOne (value n)) ∧
    (∀ n : ℕ, 1 < n → Odd n →
      value n = mexTwo (value (3 * n + 1)) (value ((3 * n + 1) / 2))) ∧
    (∀ n : ℕ, (factors n).Finite) := by
  sorry

end OMA.S_oeis_a401524
