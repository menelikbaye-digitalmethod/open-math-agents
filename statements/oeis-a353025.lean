import Mathlib

/-!
# OEIS A353025: perfect powers among concatenated permutations of 1..k are squares of non-powers

Source: https://oeis.org/A353025
Credit: Sudharsan Rajendiran

A353025 lists the terms of A352991 that are perfect powers, where A352991 consists of the numbers
obtained by concatenating (in decimal) the numbers `1, 2, ..., k` in some order, for some `k ≥ 1`.
The entry (Marco Ripà) conjectures that every term is `m^2` where `m` is not itself a perfect power.
The first term `a(1) = 1` is excluded: `1 = 1^2` and `1` counts as a perfect power in the OEIS
(A001597), so the conjecture concerns the terms greater than `1`.

Conventions: a perfect power is a number `m ^ j` with `j ≥ 2` (so `0` and `1` are perfect powers).
The concatenation of a list `l` of positive integers is the number whose little-endian decimal digit
list is the concatenation of the little-endian digit lists of the entries of `l` taken in reverse
order, i.e. `Nat.ofDigits 10 (l.reverse.flatMap (Nat.digits 10))`; for example `[10, 2]` gives `102`.
A permutation of `1, ..., k` is a list `l` with `l.Perm (List.range' 1 k)`.
-/

namespace OMA.S_oeis_a353025

/-- `N` is a perfect power: `N = m ^ j` for some `m` and some `j ≥ 2`. -/
def IsPerfectPower (N : ℕ) : Prop := ∃ m j : ℕ, 2 ≤ j ∧ N = m ^ j

/-- Decimal concatenation of a list of positive integers, first entry leftmost. -/
def concat (l : List ℕ) : ℕ := Nat.ofDigits 10 (l.reverse.flatMap (Nat.digits 10))

/-- `N` is a term of A352991: the concatenation of some permutation of `1, 2, ..., k`, `k ≥ 1`. -/
def InA352991 (N : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ l : List ℕ, l.Perm (List.range' 1 k) ∧ N = concat l

theorem main :
    ∀ N : ℕ, 1 < N → InA352991 N → IsPerfectPower N →
      ∃ m : ℕ, N = m ^ 2 ∧ ¬ IsPerfectPower m := by
  sorry

end OMA.S_oeis_a353025
