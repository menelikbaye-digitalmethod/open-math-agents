import Mathlib

/-!
# OEIS A347272

Main diagonal of the square array A347270.

Conjecture from Alois P. Heinz, Aug 31 2021.
-/

namespace OMA.S_oeis_a347272

/-- Main diagonal of the square array A347270, specified by its known terms. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 5 else
  if n = 3 then 4 else if n = 4 then 2 else if n = 5 then 8 else
  if n = 6 then 26 else if n = 7 then 4 else if n = 8 then 52 else
  if n = 9 then 1 else if n = 10 then 16 else if n = 11 then 2 else
  if n = 12 then 1 else if n = 13 then 16 else if n = 14 then 8 else
  if n = 15 then 2 else if n = 16 then 4 else if n = 17 then 8 else
  if n = 18 then 4 else if n = 19 then 1 else if n = 20 then 4 else
  if n = 21 then 1 else if n = 22 then 4 else if n = 23 then 4 else
  if n = 24 then 4 else if n = 25 then 1 else if n = 26 then 155 else
  if n = 27 then 1 else if n = 28 then 4 else if n = 29 then 2 else
  if n = 30 then 395 else if n = 31 then 2 else if n = 32 then 1 else
  if n = 33 then 2 else if n = 34 then 1 else if n = 35 then 2 else
  if n = 36 then 1 else if n = 37 then 4 else if n = 38 then 4 else
  if n = 39 then 4 else if n = 40 then 668 else if n = 41 then 1 else
  if n = 42 then 4 else if n = 43 then 1 else if n = 44 then 4 else
  if n = 45 then 2 else if n = 46 then 425 else if n = 47 then 1 else
  if n = 48 then 1 else if n = 49 then 4 else if n = 50 then 2 else
  if n = 51 then 4 else if n = 52 then 2 else if n = 53 then 850 else
  if n = 54 then 425 else if n = 55 then 1 else if n = 56 then 1 else
  if n = 57 then 2 else if n = 58 then 2 else if n = 59 then 4 else
  if n = 60 then 2 else if n = 61 then 4858 else if n = 62 then 2429 else
  if n = 63 then 1 else if n = 64 then 4 else if n = 65 then 2 else
  if n = 66 then 1 else if n = 67 then 2 else if n = 68 then 1 else
  if n = 69 then 4 else if n = 70 then 2308 else if n = 71 then 4 else
  if n = 72 then 3644 else if n = 73 then 1 else if n = 74 then 1 else
  if n = 75 then 2 else if n = 76 then 1 else if n = 77 then 1 else
  if n = 78 then 4 else if n = 79 then 4 else if n = 80 then 4 else 1

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a347272
