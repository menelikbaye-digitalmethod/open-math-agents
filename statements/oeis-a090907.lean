import Mathlib

/-!
# A090907: Ratio of products of successive rows of the irregular triangle defined in A090905.

Source: https://oeis.org/A090907
Credit: @jagraj28

The source (comment of A090907, entry by Amarnath Murthy, Dec 13 2003; the same comment is in
A090905): Conjecture: For n > 4 the last term of the n-th group is 2p where p is the largest
prime in the (n-1)th group. And these are the Bertrand primes.

Formalization choices.
1. The groups are the rows of the irregular triangle of A090905 (natural numbers in which every
   row product is a multiple of the previous): (1), (2), (3,4), (5,...,8), (9,...,14),
   (15,...,26), ... Row 1 is (1); each further row is the run of consecutive integers starting
   right after the previous row, taken as short as possible (at least one term) such that its
   product is a multiple of the product of the previous row. The data of A090905 (left sides
   1, 2, 3, 5, 9, 15, 27, ...) and of A090907 (ratios 2, 6, 140, 1287, ...) fit this reading.
2. rowEnd n is the last term of row n (n >= 1), with rowEnd 0 = 0, so row n is the interval
   [rowEnd (n-1) + 1, rowEnd n]. As short as possible is sInf of the admissible last terms
   (the set is nonempty: a product of P consecutive integers is a multiple of P).
3. The largest prime of a row is the sup of the primes in it (0 if it had none).
4. And these are the Bertrand primes: the primes p, that is the largest primes of the rows
   n - 1 >= 4, are the Bertrand primes A006992 with the same index: p = A006992(n - 1)
   (row 4 = (5,...,8) gives 7 = A006992(4), row 5 gives 13 = A006992(5), and so on).
5. A006992 (offset 1): a(1) = 2 and a(n) is the largest prime < 2*a(n-1) for n > 1, written with
   Nat.findGreatest (largest prime <= 2*a(n-1) - 1). The value at 0 is never used.
-/

namespace OMA.S_oeis_a090907

/-- Last term of row `n` of the triangle of A090905 (`rowEnd 0 = 0`, `rowEnd 1 = 1`); row `n + 2`
is the shortest nonempty run starting at `rowEnd (n + 1) + 1` whose product is a multiple of the
product of row `n + 1`. -/
noncomputable def rowEnd : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => sInf {e : ℕ | rowEnd (n + 1) < e ∧
      (∏ i ∈ Finset.Icc (rowEnd n + 1) (rowEnd (n + 1)), i) ∣
        ∏ i ∈ Finset.Icc (rowEnd (n + 1) + 1) e, i}

/-- Row `n` (for `n ≥ 1`) of the triangle of A090905. -/
noncomputable def row (n : ℕ) : Finset ℕ :=
  Finset.Icc (rowEnd (n - 1) + 1) (rowEnd n)

/-- The largest prime in row `n`. -/
noncomputable def maxPrime (n : ℕ) : ℕ :=
  ((row n).filter Nat.Prime).sup id

/-- A006992, Bertrand primes: `a 1 = 2`, `a n` is the largest prime `< 2 a (n - 1)`. -/
def A006992 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => Nat.findGreatest Nat.Prime (2 * A006992 (n + 1) - 1)

/-- Conjecture in A090907 and A090905 (Amarnath Murthy, Dec 13 2003): for `n > 4` the last term
of row `n` is `2 p` with `p` the largest prime of row `n - 1`, and these `p` are the Bertrand
primes. -/
theorem main :
    ∀ n : ℕ, 4 < n → rowEnd n = 2 * maxPrime (n - 1) ∧ maxPrime (n - 1) = A006992 (n - 1) := by
  sorry

end OMA.S_oeis_a090907
