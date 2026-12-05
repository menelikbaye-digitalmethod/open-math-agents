import Mathlib

/-!
# A342793: a(n) = (1/3)*A342786(n).

Source: https://oeis.org/A342793
Credit: @ssepic

The conjecture (comment section): "Conjecture: This is a permutation of the positive integers,
and its inverse is A342794." (A342794 is defined as the inverse of this sequence, assuming it is
a permutation, so the content of the conjecture is that `a` is a permutation of the positive
integers.) The sequence has offset 1.

Definitions from the entries:
* A342753 (the "s-induced ordering" of all 01-words, for `s = A001651`, the numbers not divisible
  by 3, and its complement `t = A008585`, the positive multiples of 3): `w(1) = 0`,
  `w(t(1)) = w(3) = 1`, and for other `n`, `w(n) = 0 w(s'(n))` if `n` is in `s` and
  `w(n) = 1 w(t'(n))` if `n` is in `t`, where `s'(n)` (resp. `t'(n)`) is the number of terms of
  `s` (resp. `t`) that are `<= n-1`. So `s'(n) = (n-1) - (n-1)/3` and `t'(n) = (n-1)/3`. The first
  words are 0, 00, 1, 000, 01, 10, 0000, 001, 100, 010, ...
  Below, `w 0` is the empty word, which makes the two base cases instances of the general rule
  (`w(1) = 0 w(s'(1)) = 0 w(0)` and `w(3) = 1 w(t'(3)) = 1 w(0)`). Words are lists of booleans,
  `false` for the letter 0 and `true` for the letter 1.
* A342786(n) = position in A342753 of the base-2 representation of `n`: the index `m ≥ 1` with
  `w(m)` equal to the binary digits of `n`, most significant first (`(Nat.bits n).reverse`).
* A342793(n) = A342786(n) / 3.

Check (by evaluating a computable copy of `w`): the definitions reproduce the listed words and
the listed terms of A342786 for `n = 1..29` and of A342793 for `n = 1..30`. The data sections
then skip the terms whose positions are large (apparently computed from a finite list of
words): the definitions give A342786(30) = 201 and A342786(31) = 363, which A342786's data omits
(it lists 36 = A342786(32) at index 30), while A342793's data lists 67 = 201/3 at index 30 and
then omits 121 = 363/3. The two data sections are thus mutually inconsistent from there on;
the definitions above follow the names of the entries.
-/

namespace OMA.S_oeis_a342793

/-- The `n`-th word of the A001651-induced ordering of 01-words (`w 0` is the empty word). -/
def w : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    if (n + 1) % 3 = 0 then true :: w (n / 3)
    else false :: w (n - n / 3)
decreasing_by all_goals omega

/-- A342786: the position `m ≥ 1` of the binary representation of `n` in the list of words. -/
noncomputable def A342786 (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ w m = (Nat.bits n).reverse}

/-- A342793(n) = A342786(n) / 3. -/
noncomputable def a (n : ℕ) : ℕ := A342786 n / 3

/-- `a` is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a342793
