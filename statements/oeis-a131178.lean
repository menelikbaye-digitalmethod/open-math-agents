import Mathlib

/-!
# A131178: Non-plane increasing unary binary (0-1-2) trees where the nodes of outdegree 1 come in 2 colors.

Source: https://oeis.org/A131178

Formalizes the OEIS data: a(1..10) = 1, 2, 5, 16, 64, 308, 1730, 11104, 80176, 643232.
The g.f. conjecture is not stated because its auxiliary function Q is undefined in the entry.

Conventions: offset 1.
-/

namespace OMA.S_oeis_a131178

/-- Next term from the list `L = [a 0, ..., a (k+1)]` with `k = L.length - 2`, using
`a (k+2) = 2 * a (k+1) + (sum_{i=1}^{k} C(k+1,i) * a i * a (k+1-i)) / 2`. -/
def nextVal (L : List ℕ) : ℕ :=
  let k := L.length - 2
  2 * L.getD (k + 1) 0 +
    (((List.range k).map fun j => Nat.choose (k + 1) (j + 1) * L.getD (j + 1) 0 * L.getD (k - j) 0).sum) / 2

/-- `seqL n = [a 0, ..., a (n+1)]`. -/
def seqL : ℕ → List ℕ
  | 0 => [0, 1]
  | n + 1 => seqL n ++ [nextVal (seqL n)]

/-- `a n`, with `a 0 = 0`, `a 1 = 1`, and the recurrence above. -/
def a (n : ℕ) : ℕ := (seqL n).getD n 0

/-- The first ten terms of A131178. -/
theorem main : (List.map a (List.range' 1 10)) = [1, 2, 5, 16, 64, 308, 1730, 11104, 80176, 643232] := by
  sorry

end OMA.S_oeis_a131178
