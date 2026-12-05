import Mathlib

/-!
# A352991: Kashihara's problem on concatenated cyclic permutations

Source: https://oeis.org/A352991 (Marco Ripà, 2022) · https://oeis.org/A001292

The entry A352991 records: "An open problem, published by Kenichiro Kashihara in 1996 [...] is to
find how many terms of A001292 [...] are powers of integers; Kashihara conjectured that there are
none (even if, clearly, A001292(1) = 1 should be disregarded in order to keep the conjecture
alive)." A001292 lists the concatenations of the cyclic permutations of `1, 2, ..., m`
(1, 12, 21, 123, 231, 312, 1234, ...).

Conventions:
* A perfect power is a number `b ^ j` with `j ≥ 2`.
* The decimal concatenation of a list `l` (first entry leftmost) is
  `Nat.ofDigits 10 (l.reverse.flatMap (Nat.digits 10))`, the same convention as the merged
  statement `oeis-a353025`; e.g. `[10, 2]` gives `102`.
* The cyclic permutations of `1, ..., m` are `(List.range' 1 m).rotate r` for `r < m`.
* The trivial term `1` (case `m = 1`) is excluded, so `m ≥ 2`.
-/

namespace OMA.S_oeis_a352991

/-- `N` is a perfect power: `N = b ^ j` for some `b` and some `j ≥ 2`. -/
def IsPerfectPower (N : ℕ) : Prop := ∃ b j : ℕ, 2 ≤ j ∧ N = b ^ j

/-- Decimal concatenation of a list of positive integers, first entry leftmost. -/
def concat (l : List ℕ) : ℕ := Nat.ofDigits 10 (l.reverse.flatMap (Nat.digits 10))

/-- Kashihara's conjecture: no term of A001292 other than `1` is a perfect power. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∀ r : ℕ, r < m →
    ¬ IsPerfectPower (concat ((List.range' 1 m).rotate r)) := by
  sorry

end OMA.S_oeis_a352991
