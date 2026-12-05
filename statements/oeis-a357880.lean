import Mathlib

/-!
# A357880: the running sum appears in the concatenation of earlier terms

Source: https://oeis.org/A357880
Credit: @jarrettbranch

A357880 is `a(1) = a(2) = 1`; for `n > 2`, `a(n)` is the smallest positive number such that
`a(n)` plus the sum of all previous terms appears in the string concatenation of
`a(1)..a(n-1)`: `1, 1, 9, 8, 79, 21, 79, ...`. (For example `a(6) = 21`, as
`a(1) + ... + a(5) + 21 = 119`, and `"119"` appears in `"119879"`.) The entry records:
*It is conjectured that all numbers eventually appear.*

Conventions:
* The string concatenation of `a(1), ..., a(n-1)` is represented by its list of decimal digits,
  most significant first: the concatenation of the lists `(Nat.digits 10 a(i)).reverse`. "Appears
  in" is `List.IsInfix` of `(Nat.digits 10 (a(n) + sum)).reverse` in that list.
* `terms n` is `[a(1), ..., a(n+2)]`. Repetitions are allowed (the definition does not require new
  values). "All numbers eventually appear" is read as every positive integer occurring. `main`
  states this.
-/

namespace OMA.S_oeis_a357880

/-- The decimal digits of `x`, most significant first. -/
def digitsMSF (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The digit string of the concatenation of the decimal representations of the entries of `L`. -/
def concatDigits (L : List ℕ) : List ℕ := (L.map digitsMSF).flatten

/-- `terms n = [a(1), ..., a(n+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 1]
  | n + 1 =>
    let L := terms n
    L ++ [sInf {m | 1 ≤ m ∧ List.IsInfix (digitsMSF (m + L.sum)) (concatDigits L)}]

/-- OEIS A357880 conjecture: every positive integer eventually appears. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ∈ terms n := by
  sorry

end OMA.S_oeis_a357880
