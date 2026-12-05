import Mathlib

/-!
# OEIS A328983: complement of A328982

Source: https://oeis.org/A328983
Credit: Sudharsan Rajendiran

A328982 is the sorted list of the numbers `5m+2` (`m ≥ 0`) together with the numbers `5m-2+eps`
(`m ≥ 1`), where `eps = 1` if the binary expansion of `m` ends in an odd number of 0's and `eps = 0`
otherwise. A328983 is its complement in the positive integers: `1, 4, 5, 6, 8, 10, 11, ...`.
A328190 is the lexicographically earliest infinite sequence of distinct positive integers such that the
sequence and its first differences have no values in common, and A328196 is its sequence of first
differences. The entry conjectures that A328983 consists of the numbers `k` such that `-k` is not a
term of A328196. We state: for every positive integer `k`, `k` is not in A328982 iff `-k` is not a
first difference of A328190.

Conventions: the number of trailing 0's in the binary expansion of `m ≥ 1` is `padicValNat 2 m`.
Sequences are indexed from `0` here (OEIS index `n+1`). Lexicographically earliest is with respect to
infinite valid sequences: `a n` is the least value `v` such that some valid sequence agrees with `a`
below `n` and takes the value `v` at `n`. The statement holds for every sequence with this property.
-/

namespace OMA.S_oeis_a328983

/-- Membership in A328982: `k = 5m+2` for some `m ≥ 0`, or `k = 5m-2+eps(m)` for some `m ≥ 1`. -/
def InA328982 (k : ℕ) : Prop :=
  (∃ m : ℕ, k = 5 * m + 2) ∨
    ∃ m : ℕ, 1 ≤ m ∧ (k : ℤ) = 5 * m - 2 + (if Odd (padicValNat 2 m) then 1 else 0)

/-- `f` is an infinite sequence of distinct positive integers whose values never coincide with
any of its first differences `f (i+1) - f i` (taken in `ℤ`). -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧ ∀ i j : ℕ, (f j : ℤ) ≠ (f (i + 1) : ℤ) - f i

/-- `a` is the lexicographically earliest valid sequence (A328190). -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, a n = sInf {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}

theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      ∀ k : ℕ, 0 < k → (¬ InA328982 k ↔ ∀ i : ℕ, (a (i + 1) : ℤ) - a i ≠ -(k : ℤ)) := by
  sorry

end OMA.S_oeis_a328983
