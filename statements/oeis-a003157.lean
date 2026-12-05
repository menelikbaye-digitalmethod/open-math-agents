import Mathlib

/-!
# A003157: A self-generating sequence (see Comments in A003156 for the definition).

Source: https://oeis.org/A003157 (definition: https://oeis.org/A003156, word: https://oeis.org/A286044,
complement: https://oeis.org/A286045)
Credit: @xor2k

Clark Kimberling, in the comment section of A003157 (May 07 2017):
  These are the positions of 1 in A286044; complement of A286045; conjecture: a(n)/n -> 4.

The whole sentence is formalized as one conjunction: (1) the terms of A003157, in increasing order,
are the positions of the letters 1 in A286044; (2) the positive integers that are terms of A003157
are exactly those that are not terms of A286045; (3) a(n)/n tends to 4.

Conventions:
* A003157 is defined by its name, which refers to the comments of A003156, where N. J. A. Sloane
  (Dec 26 2020) gives the best definition of the triple A003156, A003157, A003158 as the rows
  a(n), b(n), c(n) of a table: a(1) = 1, b(1) = 3, c(1) = 2 and thereafter
  a(n) = mex{a(i), b(i), c(i), i < n}, b(n) = a(n) + 2n, c(n) = b(n) - 1; A003157 is the row b(n).
  The mex is the least positive integer not in the set (the rows partition the positive
  integers). The general rule also gives the first column: the mex of the empty set is 1, and
  1 + 2 = 3, 3 - 1 = 2. Here `tri n` is the list of the values a(i), b(i), c(i) for i = 1..n,
  `ra n` is row a (A003156) and `a n` is row b, the sequence A003157 (offset 1). The values
  a(1), a(2), ... are 3, 8, 11, 14, 19, 24, 29, 32, 35, 40, 43, 46, 51, 54, 57, 62, 67, 72, 75,
  78, ...; computed in python from this definition and compared with DATA: identical for all
  58 terms of the entry (and for all 66 terms of DATA of A003156 for row a).
* A286044 is defined exactly as in the merged statement oeis-a286044: the {011->0}-transform of
  the Thue-Morse word A010060 (t(i) = binary digit sum of i mod 2), each 011 replaced by 0 scanning
  from left to right as the StringReplace of the entry program does; `w m` (offset 1) reads letter
  m of the transform of the first 3m+3 letters (see the notes of oeis-a286044 for why this is the
  letter of the transform of the whole word). Its values 0, 0, 1, 0, 0, 0, 0, 1, ... match DATA
  of A286044 (all 86 terms).
* A286045 is, by its name, the list of positions of 0 in A286044; `A286045 m` says that m is one
  of its terms. Positions count from 1, as the offset of A286044 is 1.
* Part (1) says that a(n) is the n-th position of a letter 1 in A286044, with `Nat.nth` counting
  from 0 (so a(n) is `Nat.nth` at n - 1). Part (2) says, for every positive integer m, that m is
  a term of A003157 if and only if m is not a term of A286045. Part (3) is the limit in the reals.
-/

namespace OMA.S_oeis_a003157

/-- The mex: the least positive integer not in the list. -/
def mex (l : List ℕ) : ℕ :=
  Nat.find (⟨l.sum + 1, Nat.succ_pos _, fun h => by
    have := List.le_sum_of_mem h
    omega⟩ : ∃ m : ℕ, 0 < m ∧ m ∉ l)

/-- `tri n` lists a(i), b(i), c(i) for i = 1..n, where a(i) = mex of the earlier values,
b(i) = a(i) + 2i, c(i) = b(i) - 1. -/
def tri : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    tri n ++ [mex (tri n), mex (tri n) + 2 * (n + 1), mex (tri n) + 2 * (n + 1) - 1]

/-- Row a of the table (A003156): a(n) = mex{a(i), b(i), c(i), i < n}, for n ≥ 1. -/
def ra (n : ℕ) : ℕ := mex (tri (n - 1))

/-- A003157 (offset 1): row b of the table, b(n) = a(n) + 2n. -/
def a (n : ℕ) : ℕ := ra n + 2 * n

/-- The Thue-Morse word A010060: t(i) = binary digit sum of i, mod 2. -/
def tm (i : ℕ) : ℕ := (Nat.digits 2 i).sum % 2

/-- The first L letters t(0), ..., t(L-1) of the Thue-Morse word. -/
def tmWord (L : ℕ) : List ℕ := (List.range L).map tm

/-- Replace each 011 by 0, scanning from left to right. -/
def rep011 : List ℕ → List ℕ
  | 0 :: 1 :: 1 :: w => 0 :: rep011 w
  | c :: w => c :: rep011 w
  | [] => []

/-- A286044(m) for m ≥ 1: letter m, counting from 1, of the {011->0}-transform of the Thue-Morse
word, read from the transform of its first 3m+3 letters. -/
def w (m : ℕ) : ℕ := (rep011 (tmWord (3 * m + 3))).getD (m - 1) 0

/-- m is a term of A286045, the positions of 0 in A286044. -/
def A286045 (m : ℕ) : Prop := 1 ≤ m ∧ w m = 0

open Filter Topology in
/-- Kimberling's sentence: A003157 lists the positions of 1 in A286044; it is the complement of
A286045; and a(n)/n tends to 4. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = Nat.nth (fun m => 1 ≤ m ∧ w m = 1) (n - 1)) ∧
    (∀ m : ℕ, 1 ≤ m → ((∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔ ¬ A286045 m)) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 4) := by
  sorry

end OMA.S_oeis_a003157
