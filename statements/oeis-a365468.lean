import Mathlib

/-!
# OEIS A365468: asymptotic conjecture

Source: https://oeis.org/A365468
Credit: @max-otc

Conjecture: a(n) ~ (2^2 / (3^16 * Pi^2)) * 256^n / n^6, where a(n) counts n X n arrays of nonnegative integers
with upper left entry 0, lower right entry n - 5, every value within 4 of its king-move distance from the upper left,
and every value increasing by 0 or 1 with each step right, diagonally southeast, or down.
Conventions: offset 1, indices 0-based inside the array, so the king distance of cell (i,j) is max i j.
The lower right entry is compared in ℤ, so n < 5 gives count 0. The value at n = 0 is irrelevant to the asymptotics.
-/

namespace OMA.S_oeis_a365468

/-- Number of valid n X n arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {f : Fin n → Fin n → ℕ |
    (∀ i j : Fin n, i.val = 0 → j.val = 0 → f i j = 0) ∧
    (∀ i j : Fin n, i.val + 1 = n → j.val + 1 = n → (f i j : ℤ) = (n : ℤ) - 5) ∧
    (∀ i j : Fin n, |(f i j : ℤ) - (max i.val j.val : ℕ)| ≤ 4) ∧
    (∀ i j i' j' : Fin n,
      ((i'.val = i.val ∧ j'.val = j.val + 1) ∨
       (i'.val = i.val + 1 ∧ j'.val = j.val + 1) ∨
       (i'.val = i.val + 1 ∧ j'.val = j.val)) →
      f i j ≤ f i' j' ∧ f i' j' ≤ f i j + 1)}

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => (2 ^ 2 / (3 ^ 16 * Real.pi ^ 2)) * (256 : ℝ) ^ n / (n : ℝ) ^ 6) := by
  sorry

end OMA.S_oeis_a365468
