import Mathlib

/-!
# OEIS A382055: m(m+1) is a pandigital-type number in base n unless n ≡ 3 (mod 4)

Source: https://oeis.org/A382055 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = least positive integer m such that when m*(m+1) is written in base n, it does
not contain the digits 0 or n-1 and contains every single digit from 1 to n-2 exactly once, or 0
if no such number exists (offset 3, data 0, 2, 6, 19, 0, 420, 924, ...; for example
924*925 = 854700, which is 1542376 in base 9).

The entry proves a(n) = 0 if n ≡ 3 (mod 4). Conjecture (from the entry): a(n) = 0 if and only
if n ≡ 3 (mod 4).

Formalization notes:
* `Good n m`: the base-n digits of m*(m+1) are exactly 1, 2, ..., n-2, each once, i.e. the
  digit list is a permutation of `List.range' 1 (n - 2)`.
* a(n) = 0 means that no m ≥ 1 is good.
-/

namespace OMA.S_oeis_a382055

/-- The base-`n` digits of `m * (m + 1)` are `1, ..., n - 2`, each exactly once. -/
def Good (n m : ℕ) : Prop := (Nat.digits n (m * (m + 1))).Perm (List.range' 1 (n - 2))

/-- For n ≥ 3, no m ≥ 1 is good exactly when n ≡ 3 (mod 4). -/
theorem main : ∀ n : ℕ, 3 ≤ n → ((¬ ∃ m : ℕ, 1 ≤ m ∧ Good n m) ↔ n % 4 = 3) := by
  sorry

end OMA.S_oeis_a382055
