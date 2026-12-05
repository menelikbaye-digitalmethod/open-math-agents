import Mathlib

/-!
# A087212: n×n grids of nonzero digits whose rows and columns are n-digit squares.

Source: https://oeis.org/A087212
Credit: @prbuckley

a(n) counts the ways to fill an n×n grid with nonzero decimal digits (1 through 9)
so that each of the n rows and each of the n columns, read as an n-digit number,
is a perfect square. The four fillings listed in the OEIS example are exactly
the a(2) = 4 such grids for n = 2; fillings are counted as distinct even if one
is a rearrangement or symmetry of another.

The data give a(n) for n = 1 through 13, and a comment of Lekraj Beedassy (the
author of the entry) says the sequence is conjectured to be complete. We read
that as the claim that there are no such grids for any larger n: a(n) = 0 for
all n ≥ 14.
-/

namespace OMA.S_oeis_a087212

open Classical

/-- The nonzero digit represented by `d : Fin 9`. -/
def digit (d : Fin 9) : ℕ := d.val + 1

/-- The n-digit number obtained by reading a row (or column) of digits left to right. -/
def rowNumber (n : ℕ) (row : Fin n → Fin 9) : ℕ :=
  (List.ofFn fun i : Fin n => digit (row i)).foldl (fun acc d => acc * 10 + d) 0

/-- An n×n grid of nonzero digits whose rows and columns are all perfect squares. -/
def IsValid (n : ℕ) (g : Fin n → Fin n → Fin 9) : Prop :=
  (∀ i, IsSquare (rowNumber n (g i))) ∧
  (∀ j, IsSquare (rowNumber n (fun i => g i j)))

/-- The number of such n×n grids (`a(0)` is unused). -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card { g : Fin n → Fin n → Fin 9 // IsValid n g }

/-- There are no such grids of size 14 or larger. -/
theorem main : ∀ n, 14 ≤ n → a n = 0 := by
  sorry

end OMA.S_oeis_a087212
