import Mathlib

/-!
# OEIS A228262: number of third differences of arrays of length 6 of numbers in 0..n

Source: https://oeis.org/A228262
Credit: Sudharsan Rajendiran

A228262(n) (offset 1) is the number of distinct third-difference arrays
`(x(i+3) - 3x(i+2) + 3x(i+1) - x(i))_{i=0..2}` of arrays `(x(0), ..., x(5))` of length 6 with
entries in `0..n`. Conjectured: the empirical closed form
`a(n) = 112n^3 - 34n^2 - 38n - 13` for `n > 4`, and, from Colin Barker (Sep 11 2018), the g.f.
`x(63 + 369x + 405x^2 - 151x^3 - 84x^4 + 30x^5 + 80x^6 - 40x^7)/(1 - x)^4` and the recurrence
`a(n) = 4a(n-1) - 6a(n-2) + 4a(n-3) - a(n-4)` for `n > 8`. All three are stated as a conjunction.

Conventions: arrays are `x : Fin 6 → ℤ` with entries in `[0, n]`; `a(n)` is the cardinality of
the image of the third-difference map `Fin 6 → ℤ` to `Fin 3 → ℤ`. The g.f. is an identity of
formal power series over `ℚ` with the denominator multiplied across; since the offset is 1, the
series is `Sum_{n ≥ 1} a(n) x^n`, i.e. its constant coefficient is `0` (our `a 0` is not used).
-/

namespace OMA.S_oeis_a228262

/-- The third-difference array of a length-6 array. -/
def thirdDiff (x : Fin 6 → ℤ) : Fin 3 → ℤ := fun i =>
  x ⟨i.val + 3, by omega⟩ - 3 * x ⟨i.val + 2, by omega⟩ + 3 * x ⟨i.val + 1, by omega⟩ -
    x ⟨i.val, by omega⟩

/-- A228262(n): the number of distinct third differences of length-6 arrays over `0..n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 6 => Finset.Icc (0 : ℤ) n).image thirdDiff).card

open PowerSeries in
theorem main :
    (∀ n > 4, (a n : ℤ) = 112 * (n : ℤ) ^ 3 - 34 * (n : ℤ) ^ 2 - 38 * n - 13) ∧
      (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 =
        X * (63 + 369 * X + 405 * X ^ 2 - 151 * X ^ 3 - 84 * X ^ 4 + 30 * X ^ 5 + 80 * X ^ 6 -
          40 * X ^ 7) ∧
      ∀ n > 8, (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  sorry

end OMA.S_oeis_a228262
