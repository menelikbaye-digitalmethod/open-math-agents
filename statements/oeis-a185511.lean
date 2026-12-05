import Mathlib

/-!
# OEIS A185511: indices of the primes in each row of the natural number array

Source: https://oeis.org/A185511

A185511 is the array whose row `n` lists, in increasing order, the numbers `m` such that
`prime(m)` (the `m`-th prime, `prime(1) = 2`) lies in row `n` of the natural number array
A000027; the array is read by antidiagonals (data: `1; 4, 2; 5, 3, 6; 10, 7, 11, 8; …`).
The comment of the entry (Clark Kimberling) says:

  If the conjecture at A185510 is true, then the A185512, as a sequence, is a permutation of
  the natural numbers.

The conjecture at A185510 is: every row of A000027 contains infinitely many primes.

The comment names A185512, but A185512 is an unrelated entry added later the same day (the
number of `(n+1) × (n+1)` arrays over `0..2` with every `2 × 2` subblock singular:
`31, 1489, 154561, …`, strictly increasing, so never a permutation). The comment stands in the
entry of A185511 and speaks of an array read as a sequence, so it refers to A185511 itself; this
is how it is read here.

Conventions:
* Row `n ≥ 1`, column `k ≥ 1` of A000027 is `T(n, k) = (n + k - 1)(n + k - 2)/2 + n`, exactly as
  in the statement of `oeis-a185510` (rows `1, 2, 4, 7, …`; `3, 5, 8, 12, …`; `6, 9, 13, 18, …`).
  The hypothesis `A185510Conjecture` is word for word the `main` of `oeis-a185510`.
* `prime m = Nat.nth Nat.Prime (m - 1)`, so `prime 1 = 2`, `prime 2 = 3`, …; only `m ≥ 1` is used.
* `S n` is the set of `m ≥ 1` such that `prime m` lies in row `n` of A000027, i.e. row `n` of
  A185511 as a set; `U n k` is its `k`-th smallest element (`k ≥ 1`), i.e. the entry of A185511 in
  row `n`, column `k`. Under the hypothesis every `S n` is infinite, so `U n k` is a genuine
  element of `S n` (no junk value of `Nat.nth` is involved).
* Reading by antidiagonals: the terms of A185511 as a sequence are `U(1,1); U(1,2), U(2,1);
  U(1,3), U(2,2), U(3,1); …`. This is the order in which A000027 numbers the cells of its array,
  so the term with index `T(n, k)` is `U(n, k)`. The sequence is therefore any `a` with
  `a (T n k) = U n k` for all `n, k ≥ 1`. Since `T` is a bijection from pairs of positive integers
  onto the positive integers, this condition is satisfiable and fixes `a i` for every `i ≥ 1`
  (`a 0` is unconstrained and plays no role).
* A permutation of the natural numbers (the positive integers, offset 1): `a` maps `{i | 1 ≤ i}`
  bijectively onto `{m | 1 ≤ m}` (`Set.BijOn`).
-/

namespace OMA.S_oeis_a185511

/-- The entry in row `n` and column `k` (both from `1`) of the natural number array A000027. -/
def T (n k : ℕ) : ℕ :=
  (n + k - 1) * (n + k - 2) / 2 + n

/-- The conjecture of A185510: every row of the natural number array contains infinitely many
primes. -/
def A185510Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → {k : ℕ | 1 ≤ k ∧ (T n k).Prime}.Infinite

/-- `x` lies in row `n` of the natural number array. -/
def InRow (n x : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ T n k = x

/-- The `m`-th prime, counted from `prime 1 = 2`. -/
noncomputable def prime (m : ℕ) : ℕ :=
  Nat.nth Nat.Prime (m - 1)

/-- Row `n` of A185511 as a set: the numbers `m ≥ 1` such that `prime m` is in row `n` of the
natural number array. -/
def S (n : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ InRow n (prime m)}

/-- The entry of A185511 in row `n` and column `k` (both from `1`): the `k`-th smallest element
of `S n`. -/
noncomputable def U (n k : ℕ) : ℕ :=
  Nat.nth (fun m => m ∈ S n) (k - 1)

/-- Kimberling's comment: if the conjecture of A185510 holds, then A185511 read by antidiagonals,
as a sequence, is a permutation of the positive integers. -/
theorem main : A185510Conjecture →
    ∀ a : ℕ → ℕ, (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → a (T n k) = U n k) →
      Set.BijOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a185511
