import Mathlib

/-!
# OEIS A037109

Source: https://oeis.org/A037109
Credit: @JensFred

The sequence starts at a(0)=3. For each subsequent term, apply n ↦ 23n+1
when n is odd and n ↦ n/2 when n is even.
-/

namespace OMA.S_oeis_a037109

def a037109Step (n : ℕ) : ℕ :=
  if n % 2 = 1 then 23 * n + 1 else n / 2

def IsA037109 (a : ℕ → ℕ) : Prop :=
  a 0 = 3 ∧ ∀ n : ℕ, a (n + 1) = a037109Step (a n)

theorem main : ∃! a : ℕ → ℕ, IsA037109 a := by
  sorry

end OMA.S_oeis_a037109
