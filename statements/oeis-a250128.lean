import Mathlib.Init

/-!
# A250128. New triforces at each iteration of the Koch–Sierpiński Ninja Star

Source: https://oeis.org/A250128 and Kyle M. Zimmer's counting table at
https://oeis.org/A250128/a250128_1.java.txt (generateTable and generateSequences).

The first row at positive times is 1, 3, 6, 12, … . For each j ≥ 1,
column j has total a(j). It gives rise to another row whose entry in
column n ≥ j+2 is 3*a(j)*firstRow(n-j-1). Earlier entries of that row
are zero. This is row k=j+1 in Zimmer's table. The sequence is the
column sum, with a(0)=0. The formula in main is Colin Barker's conjecture.
-/

namespace OMA.S_oeis_a250128

def firstRow : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | n + 3 => 2 * firstRow (n + 2)

/-- Dot product with weights 1, 2, 4, …, most recent column first. -/
def geometricSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 * geometricSum xs

/-- Dot product with the positive-time entries 1, 3, 6, 12, … of the first row. -/
def weightedRows : List Nat → Nat
  | [] => 0
  | x :: xs => x + 3 * geometricSum xs

/-- Column totals through time n in reverse order. The most recent column
is omitted from the dot product because a new row starts two times later. -/
def history : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let prev := history n
    (firstRow (n + 1) + 3 * weightedRows prev.tail) :: prev

def a (n : Nat) : Nat := (history n).headD 0

theorem main : ∀ n : Nat, a (n + 3) = 2 * a (n + 2) + 3 * a (n + 1) + 3 * a n := by
  sorry

end OMA.S_oeis_a250128
