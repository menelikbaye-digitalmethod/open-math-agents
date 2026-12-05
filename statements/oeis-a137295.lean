import Mathlib

/-!
# OEIS A137295: P-positions in sparse Atomic Wari, octal game .37

Source: https://oeis.org/A137295
Credit: Sudharsan Rajendiran

A137295 lists the P-positions (heap sizes of Grundy value 0) of the octal game .37 (sparse Atomic
Wari): a player can remove one seed from any pile, or remove two seeds from any pile and optionally
split the remainder into two piles. Known terms: 0, 3, 11, 19, 29, 45, 71, 97, 123, 149, 175, 313,
407. The entry states that the sequence is conjectured to be finite (there are no more terms below
200000); we state this conjecture: the set of P-positions is finite.

Conventions: `grundy n` is the Sprague-Grundy value of a single heap of size `n`. The code `.37`
means: removing 1 seed may leave 0 or 1 heaps (digit 3), removing 2 seeds may leave 0, 1 or 2
nonempty heaps (digit 7). With `grundy 0 = 0` the options of a heap `n` are `grundy (n-1)` (for
`n ≥ 1`) and `grundy a xor grundy (n-2-a)` for `a ≤ n-2` (for `n ≥ 2`; `a = 0` covers leaving one
heap or none). `vals n` is the list `[grundy 0, ..., grundy (n-1)]`, and `mex` searches
`0..length` (which always contains a value missing from the list).
-/

namespace OMA.S_oeis_a137295

/-- Minimum excluded value of a list of naturals. -/
def mex (S : List ℕ) : ℕ := ((List.range (S.length + 1)).find? fun k => k ∉ S).getD 0

/-- The Grundy values of the options of a heap of size `n`, given `L = [grundy 0, ..., grundy (n-1)]`. -/
def opts (n : ℕ) (L : List ℕ) : List ℕ :=
  (if 1 ≤ n then [L.getD (n - 1) 0] else []) ++
    (if 2 ≤ n then (List.range (n - 1)).map fun a => L.getD a 0 ^^^ L.getD (n - 2 - a) 0 else [])

/-- `vals n = [grundy 0, ..., grundy (n-1)]`. -/
def vals : ℕ → List ℕ
  | 0 => []
  | n + 1 => let L := vals n; L ++ [mex (opts n L)]

/-- The Sprague-Grundy value of a heap of size `n` in octal game .37. -/
def grundy (n : ℕ) : ℕ := (vals (n + 1)).getD n 0

theorem main : Set.Finite {n : ℕ | grundy n = 0} := by
  sorry

end OMA.S_oeis_a137295
