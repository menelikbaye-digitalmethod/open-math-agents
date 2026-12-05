import Mathlib

/-!
# A321321: Numbers n for which the "partition-and-add" operation applied to the binary
representation of n results in only one power of 2

Source: https://oeis.org/A321321
Author of the entry: Jeffrey Shallit, Nov 04 2018.

Conjecture (from the entry): "Conjecture: With the exception of a(1) = 1 and a(17) = 31,
all terms have a binary weight of 2 or 3. - Peter Kagey, Jun 14 2019"

Formalization notes.
* The binary representation of n is `(Nat.digits 2 n).reverse` (most significant bit first).
  The partition-and-add operation cuts this string into contiguous nonempty pieces (pieces may
  have leading zeros), reads every piece as a binary number and adds them; the entry's example
  for 13 = 1101 lists the sums 13, 6, 4, 7, 3, 4, 4, 3 of all 8 cuttings, the trivial one included.
* `go ds cur tot` runs over the remaining bits `ds`, where `cur` is the value of the piece being
  read and `tot` the sum of the finished pieces: the next bit either extends the current piece
  or starts a new one. So `sums n` is the set of all results of the operation on n.
* n is a term when exactly one element of `sums n` is a power of 2 (x is a power of 2 iff
  2^k = x for some k, and such a k is at most x).
* The binary weight of n is `(Nat.digits 2 n).sum`. The conjecture says that every term other
  than 1 and 31 has binary weight 2 or 3; it is stated for the set of terms, which is the same
  as the statement about a(n) for all n.
-/

namespace OMA.S_oeis_a321321

/-- All sums obtained by cutting the remaining bits `ds`, with current piece value `cur`
and finished total `tot`. -/
def go : List ℕ → ℕ → ℕ → Finset ℕ
  | [], cur, tot => {tot + cur}
  | d :: ds, cur, tot => go ds (2 * cur + d) tot ∪ go ds d (tot + cur)

/-- The results of the partition-and-add operation on the binary representation of n. -/
def sums (n : ℕ) : Finset ℕ :=
  match (Nat.digits 2 n).reverse with
  | [] => {0}
  | d :: ds => go ds d 0

/-- n is a term of A321321. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ ((sums n).filter (fun x => ∃ k < x + 1, 2 ^ k = x)).card = 1

theorem main : ∀ n : ℕ, IsTerm n → n ≠ 1 → n ≠ 31 →
    (Nat.digits 2 n).sum = 2 ∨ (Nat.digits 2 n).sum = 3 := by
  sorry

end OMA.S_oeis_a321321
