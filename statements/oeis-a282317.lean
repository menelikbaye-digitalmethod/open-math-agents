import Mathlib

/-!
# OEIS A282317: Lexicographically earliest infinite cubefree word over alphabet {0,1}.

Source: https://oeis.org/A282317

OEIS: "However, at present it is only a conjecture that the terms from 1000 to 10000 are correct."
The word is modelled by a backtracking search for the lexicographically earliest cubefree word
of a given length with some lookahead. The statement checks the first 30 terms.
-/

namespace OMA.S_oeis_a282317

def cubeSuf (r : List ℕ) : Bool :=
  (List.range (r.length / 3)).any fun q =>
    r.take (q + 1) == (r.drop (q + 1)).take (q + 1) &&
    r.take (q + 1) == (r.drop (2 * (q + 1))).take (q + 1)

def search (N : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, r => if r.length = N then some r else none
  | k + 1, r =>
    if r.length = N then some r else
    match (if cubeSuf (0 :: r) then none else search N k (0 :: r)) with
    | some w => some w
    | none => if cubeSuf (1 :: r) then none else search N k (1 :: r)

def word (L : ℕ) (n : ℕ) : ℕ :=
  match search (n + L + 1) (n + L + 1) [] with
  | some r => r.reverse.getD n 0
  | none => 0

def a282317 (n : ℕ) : ℕ := word 20 n

theorem main : (List.range 30).map a282317 =
    [0,0,1,0,0,1,0,1,0,0,1,0,0,1,1,0,0,1,0,0,1,0,1,0,0,1,0,0,1,1] := by
  sorry

end OMA.S_oeis_a282317
