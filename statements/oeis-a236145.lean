import Mathlib

/-!
# OEIS A236145: records in the continued fraction of Sum_{k >= 2} 2^(-Fibonacci(k))

Source: https://oeis.org/A236145
Credit: Sudharsan Rajendiran

A236145 (offset 1) lists the records in the continued fraction expansion (A006518) of the constant
`x = Sum_{k >= 2} 2^(-F(k))`, where `F` are the Fibonacci numbers. It starts
`1, 10, 14, 124, 2039, 262111, 536870655, ...`. The entry conjectures a closed form for `n > 4`,
written there as `a(n) = 2^L(n) - 2^F(n) - 1` with `L` the Lucas numbers (A000032).

Formalization conventions.
* The continued fraction `x = [c 0; c 1, c 2, ...]` is computed by the usual algorithm: `r 0 = x`,
  `r (i+1) = 1 / fract (r i)`, `c i = floor (r i)`. The records are taken among the partial quotients
  `c 1, c 2, ...` (the integer part `c 0 = 0` is excluded), a record being a term strictly larger
  than all earlier ones; the first partial quotient is a record. This reproduces the data and the
  record positions `2, 7, 9, 13, 19, ...` listed in the entry (counted in the A006518 data list).
* The closed form as printed does not match the data with the standard Fibonacci numbers
  (`F(4) = 3`, `F(5) = 5`): for `n = 5` it gives `2^11 - 2^5 - 1 = 2015`, but `a(5) = 2039 =
  2^11 - 2^3 - 1`. The data for `n = 5, ..., 11` agree with `2^L(n) - 2^F(n-1) - 1` (we checked this
  with exact rational arithmetic), so the Fibonacci index in the printed formula is shifted by one;
  we state the conjecture in this corrected form, `a(n) = 2^L(n) - 2^F(n-1) - 1` for `n > 4`, over `ℤ`.
-/

namespace OMA.S_oeis_a236145

/-- The constant `Sum_{k >= 2} 2^(-F(k))`. -/
noncomputable def x : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ Nat.fib (k + 2)

/-- The complete quotients of the continued fraction of `x`. -/
noncomputable def r : ℕ → ℝ
  | 0 => x
  | i + 1 => (Int.fract (r i))⁻¹

/-- The partial quotients `c i = floor (r i)` (A006518, with `c 0 = 0` the integer part). -/
noncomputable def c (i : ℕ) : ℤ := ⌊r i⌋

/-- Position `i >= 1` is a record: `c i` exceeds all of `c 1, ..., c (i-1)`. -/
def IsRecord (i : ℕ) : Prop := 1 ≤ i ∧ ∀ j, 1 ≤ j → j < i → c j < c i

/-- A236145(n) for `n >= 1`: the `n`-th record value. -/
noncomputable def a (n : ℕ) : ℤ := c (Nat.nth IsRecord (n - 1))

/-- The Lucas numbers A000032. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem main :
    ∀ n : ℕ, 4 < n → a n = 2 ^ lucas n - 2 ^ Nat.fib (n - 1) - 1 := by
  sorry

end OMA.S_oeis_a236145
