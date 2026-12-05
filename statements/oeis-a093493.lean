import Mathlib

/-!
# A093493: total divisor symmetry of n

Source: https://oeis.org/A093493
Credit: @trnorga

The entry defines the total divisor symmetry of `n` to be the number of values `r` takes such that
`n - r` and `n + r` have the same number of divisors, and lists it for `n >= 1` (OEIS offset 1).
Equivalently (entry comment), the number of partitions of `2n` into two parts with equal numbers of
divisors. The PARI code in the entry is `a(n) = sum(r=1, n-1, numdiv(n-r)==numdiv(n+r))`, so `r`
ranges over `1 <= r < n`.

Conjectures of the entry, quoted: `(1) No term is zero for n > 3. (2) Every number k appears
finitely many times in the sequence. i.e. for every k there exists a number f(k) so that for all
n > f(k), a(n) > k.` `main` is their conjunction: part (1) is stated as `a n ≠ 0` for `3 < n`, and
part (2) as the finiteness of the set of indices `n` with `a n = k`, which is exactly what `every
number k appears finitely many times` says.

Validation against the b-file b093493.txt (terms `n = 1..83`): the definition below reproduces all
83 listed terms; in particular `a 1 = a 2 = a 3 = 0`, `a 4 = 1`, `a 15 = 5` with `r` in
`{2, 3, 4, 7, 8}`, matching the entry's EXAMPLE line.
-/

namespace OMA.S_oeis_a093493

/-- A093493: the number of `r` with `1 <= r < n` such that `n - r` and `n + r` have the same number
of divisors. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {r : ℕ | 1 ≤ r ∧ r < n ∧ (n - r).divisors.card = (n + r).divisors.card}

theorem main : (∀ n : ℕ, 3 < n → a n ≠ 0) ∧ ∀ k : ℕ, {n : ℕ | a n = k}.Finite := by
  sorry

end OMA.S_oeis_a093493
