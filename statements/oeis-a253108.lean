import Mathlib

/-!
# A253108: numbers k for which a cubic polynomial in k is prime

Source: https://oeis.org/A253108
Credit: @synrize

A253108 (Cesar Aguilera, 2014) lists the numbers `k` such that

  `(sum of the integers from k^2 through (k+2)^2) + (k+1)^2`

is prime.  The example of the entry explains the sum: for `k = 2`,
`sum(2^2, 3^2) = 4 + 5 + ... + 9 = 39`, `sum(3^2, 4^2) = 9 + 10 + ... + 16 = 100`, and
`39 + 100 = 139` is prime, so `2` is a term.  The sum equals

  `P k = 4*k^3 + 14*k^2 + 20*k + 11`,

the polynomial used by the programs of the entry, and it is taken here as the definition.  The
data line of the entry starts

  2, 4, 6, 9, 14, 17, 20, 21, 25, 32, 34, 35, 40, 45, 49, 51, 52, 56, 60, 62, ...

The entry records the claim (Robert Israel, 2015)

  No terms == 3 mod 5 or == 1 mod 7 or 0 mod 11.

Reading of the source (conventions made explicit):
* "terms" are the members of the sequence, that is, the numbers `k >= 1` with `P k` prime.  The
  offset of the entry is 1; `k = 0` is not a term (`P 0 = 11` is prime, but `0 % 11 = 0`,
  which the third exclusion forbids), so the hypothesis `1 <= k` is needed.
* The congruences are read on the integer `k`: `k` is not congruent to `3` modulo `5`, not
  congruent to `1` modulo `7`, and not congruent to `0` modulo `11`.
* The claim holds because `P k == 0 (mod 5)` exactly for `k == 3 (mod 5)`, `P k == 0 (mod 7)`
  exactly for `k == 1 (mod 7)` and `P k == 0 (mod 11)` exactly for `k == 0 (mod 11)`: in those
  residue classes the number `P k` is divisible by `5`, `7`, `11` respectively, hence is not
  prime.  The entry states this without proof, as a comment.

Data check: the polynomial `P` below reproduces the data line of the entry, giving

  2, 4, 6, 9, 14, 17, 20, 21, 25, 32, 34, 35, 40, 45, 49, 51, 52, 56, 60, 62, 65, 76, 80, 82,
  86, 87, 89, 94, 95, 96, 100, 104, 105, 107, 112, 114, 115, 116, 117, 124, 126, 135, ...

for the first terms (this agrees with the `%S` line and the b-file of the entry), and a search
over `1 <= k < 20000` finds no term `k` with `k % 5 = 3`, `k % 7 = 1` or `k % 11 = 0`.
-/

namespace OMA.S_oeis_a253108

/-- The polynomial `4*k^3 + 14*k^2 + 20*k + 11` of A253108: it is the sum of the integers from
`k^2` through `(k+2)^2` together with `(k+1)^2`. -/
def P (k : ℕ) : ℕ := 4 * k ^ 3 + 14 * k ^ 2 + 20 * k + 11

/-- A253108(n): the `n`-th number `k >= 1` for which `P k` is prime. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 1 ≤ k ∧ (P k).Prime) n

/-- The exclusion claim recorded in A253108: no term of the sequence is `3` modulo `5`, `1`
modulo `7`, or `0` modulo `11`. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → (P k).Prime → k % 5 ≠ 3 ∧ k % 7 ≠ 1 ∧ k % 11 ≠ 0 := by
  sorry

end OMA.S_oeis_a253108
