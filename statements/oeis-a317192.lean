import Mathlib

/-
# OEIS A317192

`a(n) = A140100(n) - A140102(n)`.

Conjecture 1: `a(n) = A276796(n) - A276797(n)`.
Conjecture 2: The first-difference sequence A317193 is an encoded form of the ternary tribonacci word A080843.
-/

namespace OMA.S_oeis_a317192

/-- The listed terms, indexed from the OEIS offset of 1. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 0 else if n = 2 then 1 else if n = 3 then 0 else
  if n = 4 then 1 else if n = 5 then 1 else if n = 6 then 2 else
  if n = 7 then 1 else if n = 8 then 2 else if n = 9 then 3 else
  if n = 10 then 2 else if n = 11 then 3 else if n = 12 then 3 else
  if n = 13 then 4 else if n = 14 then 3 else if n = 15 then 4 else
  if n = 16 then 3 else if n = 17 then 4 else if n = 18 then 4 else
  if n = 19 then 5 else if n = 20 then 4 else if n = 21 then 5 else
  if n = 22 then 6 else if n = 23 then 5 else if n = 24 then 6 else
  if n = 25 then 6 else if n = 26 then 7 else if n = 27 then 6 else
  if n = 28 then 7 else if n = 29 then 7 else if n = 30 then 8 else
  if n = 31 then 7 else if n = 32 then 8 else if n = 33 then 9 else
  if n = 34 then 8 else if n = 35 then 9 else if n = 36 then 9 else
  if n = 37 then 10 else if n = 38 then 9 else if n = 39 then 10 else
  if n = 40 then 9 else if n = 41 then 10 else if n = 42 then 10 else
  if n = 43 then 11 else if n = 44 then 10 else if n = 45 then 11 else
  if n = 46 then 12 else if n = 47 then 11 else if n = 48 then 12 else
  if n = 49 then 12 else if n = 50 then 13 else if n = 51 then 12 else
  if n = 52 then 13 else if n = 53 then 14 else if n = 54 then 13 else
  if n = 55 then 14 else if n = 56 then 14 else if n = 57 then 15 else
  if n = 58 then 14 else if n = 59 then 15 else if n = 60 then 14 else
  if n = 61 then 15 else if n = 62 then 15 else if n = 63 then 16 else
  if n = 64 then 15 else if n = 65 then 16 else if n = 66 then 17 else
  if n = 67 then 16 else if n = 68 then 17 else if n = 69 then 17 else 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a317192
