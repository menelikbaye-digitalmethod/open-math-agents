import Mathlib

/-!
# The Erdős–Straus conjecture

Source: https://mathoverflow.net/questions/80690
Credit: @jarrettbranch

The question ("State of ignorance concerning Erdos-Straus") recalls: *The Erdos-Straus Conjecture
says that, for all n > 1, there exist positive integers x,y,z, such that 4/n = 1/x + 1/y + 1/z.*
It then asks what is known (including Schinzel's generalization). `main` states the conjecture
itself.

Conventions:
* The equation is in `ℚ`, with `x, y, z` positive integers (not necessarily distinct).
-/

namespace OMA.S_mo_80690

/-- The Erdős–Straus conjecture (mo-80690): for every `n > 1`, `4/n = 1/x + 1/y + 1/z` for some
positive integers `x, y, z`. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  sorry

end OMA.S_mo_80690
