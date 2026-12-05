import Mathlib

/-!
# A285331: Inverse for A285332: a(1) = 0, a(2) = 1, a(A019565(n)) = 2*a(n), a(A065642(n)) = 1 + 2*a(n).

Source: https://oeis.org/A285331
Credit: @lukemuz

The source comment (A285331): *For the question whether this sequence and A285332 are permutations
of natural numbers, see comments in A285332 and the conjecture stated in A019565.*

A285332 (https://oeis.org/A285332): *a(0) = 1, a(1) = 2, a(2n) = A019565(a(n)),
a(2n+1) = A065642(a(n)).* Its comments: *Note the indexing: the domain starts from 0, while the
range excludes zero*, and *it is certainly also an open question whether this is a permutation of
the natural numbers*. A019565 (https://oeis.org/A019565) adds: *If either of the conjectures is
false (there are cycles), then certainly neither sequence A285332 nor its inverse A285331 can be a
permutation of natural numbers.*

`main` states the permutation property: A285332 is a bijection from the natural numbers (starting
at 0) onto the positive integers.

Readings chosen.
* A285331 is defined in the source only as the inverse of A285332 (a(A285332(n)) = n), and M. F.
  Hasler remarks there that *it is actually not clear whether the sequence is well defined*. Both
  sequences are permutations exactly when A285332 is a bijection from {0, 1, 2, ...} onto
  {1, 2, 3, ...}; A285331 is then its inverse. So the question is stated once, for A285332, with
  the domain and range the source gives (domain from 0, range excluding 0).
* The answer is not known. Following the convention for open questions, `main` states the
  affirmative answer, the one the A019565 conjecture (no cycles) points to. A disproof refutes it.
* A019565(n) = Product of prime(k+1) over the positions k of the 1-bits of n, with positions
  counted from 0. Here `Nat.bitIndices n` lists those positions and `Nat.nth Nat.Prime k` is
  prime(k+1) (so `Nat.nth Nat.Prime 0 = 2`). A019565(0) = 1 (empty product).
* A065642(1) = 1, and for n > 1, A065642(n) is the least m > n with the same prime factors as n
  ignoring multiplicity, i.e. `m.primeFactors = n.primeFactors`. The set is nonempty for n > 1
  (it contains n ^ 2), so `sInf` is that least element. A065642(0) is not defined by the source and
  is never used below, since every value of A285332 is positive.
* The recursion a(2n) = A019565(a(n)), a(2n+1) = A065642(a(n)) is applied for n >= 1, where the
  base values a(0) = 1 and a(1) = 2 take over: for n = 0 it would contradict them. Unfolding gives
  the data of A285332: 1, 2, 3, 4, 6, 9, 5, 8, 15, 12, 14, 27, 10, 25, 7, 16, ...
-/

namespace OMA.S_oeis_a285331

/-- A019565: the product of `prime(k+1)` over the positions `k` of the 1-bits of `n`. -/
noncomputable def A019565 (n : ℕ) : ℕ :=
  (n.bitIndices.map (Nat.nth Nat.Prime)).prod

/-- A065642: `a(1) = 1`; for `n > 1`, the least `m > n` with the same set of prime factors as `n`. -/
noncomputable def A065642 (n : ℕ) : ℕ :=
  if n = 1 then 1 else sInf {m : ℕ | n < m ∧ m.primeFactors = n.primeFactors}

/-- A285332: `a(0) = 1`, `a(1) = 2`, `a(2n) = A019565(a(n))`, `a(2n+1) = A065642(a(n))`. -/
noncomputable def A285332 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    if (n + 2) % 2 = 0 then A019565 (A285332 ((n + 2) / 2))
    else A065642 (A285332 ((n + 2) / 2))
decreasing_by all_goals omega

/-- A285332 (and hence its inverse A285331) is a permutation: a bijection from the natural numbers
`0, 1, 2, ...` onto the positive integers `1, 2, 3, ...`. -/
theorem main : Set.BijOn A285332 Set.univ (Set.Ioi 0) := by
  sorry

end OMA.S_oeis_a285331
