import Mathlib

/-!
# A finite ternary progression-free set
The question mentions the construction using ternary digits 0 and 1.
For integers from 0 to 26 this gives eight numbers and contains no
three-term arithmetic progression with distinct endpoints.

Source: https://mathoverflow.net/questions/80085
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_80085

def ternarySet : Finset ℕ := (Finset.range 27).filter fun n =>
  n % 3 ≠ 2 ∧ n / 3 % 3 ≠ 2 ∧ n / 9 % 3 ≠ 2

theorem main : ternarySet.card = 8 ∧
    ∀ a ∈ ternarySet, ∀ b ∈ ternarySet, ∀ c ∈ ternarySet,
      a < b → b < c → a + c ≠ 2*b := by sorry

end OMA.S_mo_80085