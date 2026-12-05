import Mathlib

/-!
# OEIS A120643: fractal initial sequences of length n ending in k

Source: https://oeis.org/A120643
Credit: Sudharsan Rajendiran

T(n,k) is the number of fractal initial sequences of length n (new values being successive
integers) whose last term is k. A finite sequence is such an initial sequence when the result of
removing the first instance of each value is an initial segment of the sequence, and the first
instances of the values are 1, 2, 3, ... in order. The entry conjectures that column 1 of the
table, T(n,1), is A007059(n). We use the characterization of A007059(n), n >= 1, recorded in that
entry (Joerg Arndt): the number of compositions of n in which every part after the first is
smaller than the first part.

Conventions: sequences are lists of positive integers; the values of a length-n sequence lie in
`1..n` (each value is at most one more than the maximum of the earlier values), so we count lists
`List.ofFn v` for `v : Fin n → ℕ` with entries in `Finset.Icc 1 n`. `trim l` keeps exactly the
entries of `l` that already occurred earlier in `l` (i.e. removes the first instance of each value).
The conjecture is stated for all `n ≥ 1` (the table has offset 1).
-/

namespace OMA.S_oeis_a120643

/-- Remove the first instance of each value from a list: keep the entries at positions `i` whose
value already occurs among the first `i` entries. -/
def trim (l : List ℕ) : List ℕ :=
  (List.range l.length).filterMap fun i =>
    if l.getD i 0 ∈ l.take i then some (l.getD i 0) else none

/-- `l` is a fractal initial sequence with new values being successive integers: every entry is at
most one more than the maximum of the earlier entries, and removing the first instance of each
value yields an initial segment of `l`. (Entries are assumed positive.) -/
abbrev IsFractalInit (l : List ℕ) : Prop :=
  (∀ i ∈ Finset.range l.length, l.getD i 0 ≤ (l.take i).foldr max 0 + 1) ∧ trim l <+: l

/-- A120643: T(n,k), the number of fractal initial sequences of length `n` whose last term is `k`. -/
def T (n k : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter
    (fun v => IsFractalInit (List.ofFn v) ∧ (List.ofFn v).getLastD 0 = k)).card

/-- A007059(n) for `n ≥ 1`: the number of compositions of `n` in which every part after the first
is smaller than the first part. -/
def b (n : ℕ) : ℕ :=
  (Finset.univ.filter fun c : Composition n => ∀ x ∈ c.blocks.tail, x < c.blocks.headI).card

/-- Conjecture: column 1 of A120643 is A007059, i.e. T(n,1) = A007059(n) for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n 1 = b n := by
  sorry

end OMA.S_oeis_a120643
