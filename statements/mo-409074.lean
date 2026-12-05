import Mathlib

/-!
# Primes among the digit permutations of 1, 2, ..., n

Source: https://mathoverflow.net/questions/409074 (MathOverflow question 409074, CC BY-SA).

The post considers S(n), the set of numbers obtained by permuting the decimal digits of the
consecutive integers 1, 2, ..., n (leading zeros allowed), and P(n), the primes in S(n).
It states two precise facts:
- S(n) contains no prime when n is not of the form 3k + 1 (the digit sum, hence every
  element of S(n), is divisible by 3);
- |P(4)| = 4.
It then asks for more data, heuristics and literature about a conjectured asymptotic
(D(3k+1) - 1)! / |P(3k+1)| tending to 1, where D(m) is the number of digits of 1, ..., m.
This file formalizes the two stated facts.

Reading choices:
- `digitsUpTo n` lists the decimal digits of 1, ..., n (in some fixed order; only the
  multiset matters). An element of S(n) is `Nat.ofDigits 10 L` for a list `L` that is a
  rearrangement (`List.Perm`) of these digits; `Nat.ofDigits` reads the list little-endian,
  which is harmless since all rearrangements are allowed, and a zero digit in the most
  significant position is a leading zero, as the post allows.
- Not of the form 3k + 1 is read as `n % 3 ≠ 1`, for every natural number `n` (for `n = 0`
  the only element is `0`, which is not prime).
- |P(4)| is the number of distinct primes in S(4), written with `Set.ncard`.

Status: both facts are elementary and were checked by us (the first by the digit-sum rule
for 3, the second by listing the 24 elements of S(4); the primes are 1423, 2143, 2341,
4231). The April 2024 Stack Exchange data dump was used; later answers were not seen.

Not stated: the values |P(7)| = 534 and |P(10)| = 2808500 reported in the post (we
confirmed 534 numerically), and the conjectured asymptotic, which is open.
-/

namespace OMA.S_mo_409074

/-- The decimal digits of the numbers `1, 2, ..., n`. -/
def digitsUpTo (n : ℕ) : List ℕ := (List.range' 1 n).flatMap (fun k => Nat.digits 10 k)

/-- `S n`: the numbers whose digit string, leading zeros allowed, rearranges the digits of
`1, 2, ..., n`. -/
def S (n : ℕ) : Set ℕ := {m | ∃ L : List ℕ, L.Perm (digitsUpTo n) ∧ m = Nat.ofDigits 10 L}

theorem main : (∀ n : ℕ, n % 3 ≠ 1 → ∀ m ∈ S n, ¬ m.Prime) ∧
    {m | m ∈ S 4 ∧ m.Prime}.ncard = 4 := by
  sorry

end OMA.S_mo_409074
