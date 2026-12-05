import Mathlib

/-!
# A261671: the map `f(4m+1) = 12m+3`, `f(4m+3) = 2m+1` on the odd numbers

Source: https://oeis.org/A261671
Credit: @trnorga

The entry states (Comments) that the sequence is best read as a map on the odd numbers
`1, 3, 5, 7, ...`, namely `f (4m+1) = 12m+3` and `f (4m+3) = 2m+1` — subtract 1 and halve if the
result is odd, otherwise multiply by 3 — with the sequence itself given by `a(n) = f (2n+1)`,
i.e. `a(n) = 6n+3` for `n` even and `a(n) = n` for `n` odd (checked against the b-file).

The conjecture recorded there, attributed to the Comments of A135730, is that iterating `f` from
any positive odd number always reaches one of `1`, `9`, `33`: these are the smallest elements of
the cycles `(1, 3)`, `(9, 27, 13, 39, 19)` and
`(33, 99, 49, 147, 73, 219, 109, 327, 163, 81, 243, 121, 363, 181, 543, 271, 135, 67)`.

`f` is totalised to all of `ℕ` by the same two rules. They cover every odd input, and odd inputs
stay odd: `3 * d` is odd, and `(d - 1) / 2` for `d ≡ 3 (mod 4)` is odd. So `f` maps positive odd
numbers to positive odd numbers, as the source intends.

`main` is the conjecture as stated: the orbit of any positive odd number meets `{1, 9, 33}`.
-/

namespace OMA.S_oeis_a261671

/-- The map of A261671 on the odd numbers: `4m+1 ↦ 12m+3` and `4m+3 ↦ 2m+1`. -/
def f (d : ℕ) : ℕ := if d % 4 = 1 then 3 * d else (d - 1) / 2

/-- A261671: `a(n) = f(2n+1)`, that is `6n+3` for even `n` and `n` for odd `n`. -/
def a (n : ℕ) : ℕ := f (2 * n + 1)

/-- Conjecture of A261671: iterating `f` from any positive odd number reaches `1`, `9` or `33`. -/
theorem main : ∀ d : ℕ, Odd d → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a261671
