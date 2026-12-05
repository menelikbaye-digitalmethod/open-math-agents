import Mathlib

namespace OMA.S_oeis_a280850

/-- Row n of A196020, using zero-based list positions for its columns. -/
def initialRow (n : ℕ) : List ℕ :=
  ((List.range n).filter (fun j => (j + 1) * (j + 2) / 2 ≤ n)).map fun j =>
    let k := j + 1
    if (n - k * (k + 1) / 2) % k = 0 then 2 * n / k - k else 0

def pairColumn (state : List ℕ × List (ℕ × ℕ)) (entry : ℕ × ℕ) :
    List ℕ × List (ℕ × ℕ) :=
  let (row, unmatched) := state
  let (j, y) := entry
  if y = 0 then state
  else if j % 2 = 0 then (row, (j, y) :: unmatched)
  else
    match unmatched with
    | [] => state
    | (i, x) :: rest =>
        let z := (x - y) / 2
        ((row.set i z).set j z, rest)

/-- A280850 pairs each positive even-indexed term with the nearest
unused positive odd-indexed term to its left. -/
def row (n : ℕ) : List ℕ :=
  let initial := initialRow n
  (initial.zipIdx.map Prod.swap |>.foldl pairColumn (initial, [])).1

/-- The predicted A296508 row takes the odd columns followed by the even columns in reverse. -/
def prediction (n : ℕ) : List ℕ :=
  let entries := (row n).zipIdx
  ((entries.filter fun e => e.2 % 2 = 0).map Prod.fst) ++
    (((entries.filter fun e => e.2 % 2 = 1).map Prod.fst).reverse)

theorem main : prediction 75 = [38, 21, 3, 0, 0, 0, 21, 0, 0, 0, 38] := by
  sorry

end OMA.S_oeis_a280850
