import Mathlib

/-!
# OEIS A321002: block sums of the run-lengthening map A175046

A321002: a(0)=3; thereafter a(n) = 20*6^(n-1)-2^(n-1). Offset 0.
Source: https://oeis.org/A321002

Conjecture quoted from the comments of the entry (N. J. A. Sloane, Nov 01 2018):
  "Conjectured to be the sum of A175046(i) for 2^n <= i < 2^(n+1)."
(The entry adds: "Conjecture is true (see comments in A175046). - Chai Wah Wu,
Nov 18 2018".)

A175046 (https://oeis.org/A175046, offset 1): "Write n in binary, then increase
each run of 0's by one 0, and increase each run of 1's by one 1. a(n) is the
decimal equivalent of the result."

Definitions.
* `extRuns` lengthens every maximal run of equal entries of a list by one more
  copy of its entry: it copies the list and emits one extra copy of an entry
  exactly when that entry is the last one of its run (the next entry differs or
  the list ends).
* `A175046 n` applies `extRuns` to the binary digits of n (`Nat.digits 2 n`,
  least significant digit first; lengthening runs commutes with reversing the
  list) and reads the result back as a binary number.
* `a n` is the closed form in the name of A321002. For n >= 1 we have
  20*6^(n-1) > 2^(n-1), so the natural subtraction never truncates.

The statement is the conjecture for every n >= 0 (the entry has offset 0; for
n = 0 the block is {1} and A175046(1) = 3 = a(0)).

Checked: `A175046` reproduces all 54 DATA terms A175046(1..54) of that entry,
`a` reproduces all 24 DATA terms a(0..23) of A321002, and the identity itself
was evaluated for n = 0..13.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a321002

/-- Lengthen every maximal run of equal entries by one. -/
def extRuns : List ℕ → List ℕ
  | [] => []
  | [b] => [b, b]
  | b :: c :: l => if b = c then b :: extRuns (c :: l) else b :: b :: extRuns (c :: l)

/-- A175046: lengthen every run of the binary expansion of n by one. -/
def A175046 (n : ℕ) : ℕ := Nat.ofDigits 2 (extRuns (Nat.digits 2 n))

/-- A321002: a(0) = 3 and a(n) = 20*6^(n-1) - 2^(n-1) for n >= 1. -/
def a (n : ℕ) : ℕ := if n = 0 then 3 else 20 * 6 ^ (n - 1) - 2 ^ (n - 1)

theorem main : ∀ n : ℕ, a n = ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), A175046 i := by
  sorry

end OMA.S_oeis_a321002
