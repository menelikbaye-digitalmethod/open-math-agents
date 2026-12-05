import Mathlib

/-!
# A251719: least k such that A250474(k) > n

Source: https://oeis.org/A251719
Related: https://oeis.org/A250474 , https://oeis.org/A251723

Conjecture as stated in the comments of A251719 (Antti Karttunen):

"Provided that A250474 is strictly increasing (implied for example if either Legendre's or
Brocard's conjecture is true) then all natural numbers occur in this sequence, in order, and
after three 1's, each n+1 appears for the first time at A250474(n). Thus from n=2 onward,
each n occurs A251723(n-1) times."

Formalization notes.
* `prime n` is the n-th prime with `prime 1 = 2` (Mathlib's `Nat.nth Nat.Prime` is 0-based).
* A250474 (offset 1): number of times prime(n) occurs as the least prime factor among the
  numbers 1 .. prime(n)^3. For a prime `p`, `p` is the least prime factor of `k` exactly when
  `p ∣ k` and no prime `q < p` divides `k`; this is the predicate counted by `lpfCount`.
* A251719 (offset 1): `a n` is the least `k` (with `k ≥ 1`, the offset of A250474) such that
  `A250474 k > n`, formalized as `sInf`. Without the proviso the set could a priori be empty,
  and then `sInf` gives the junk value `0`; under the proviso it is nonempty.
* A251723 (offset 1): first differences `A250474(n+1) - A250474(n)`, taken in `ℤ`.
* "Strictly increasing" for A250474 is stated on its domain `n ≥ 1`.
* "All natural numbers occur, in order": `a` is nondecreasing on `n ≥ 1` and every `m ≥ 1`
  equals some `a n` with `n ≥ 1` (the terms of A251719 are positive).
* "After three 1's, each n+1 appears for the first time at A250474(n)": `a 1 = a 2 = a 3 = 1`
  and, for every `n ≥ 1`, `a (A250474 n) = n + 1` while `a m ≠ n + 1` for `1 ≤ m < A250474 n`.
* "From n=2 onward, each n occurs A251723(n-1) times": the set of indices `m ≥ 1` with
  `a m = n` has cardinality `A251723 (n - 1)`.
-/

namespace OMA.S_oeis_a251719

/-- The n-th prime, 1-based: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Number of `k ∈ [1, p^3]` whose least prime factor is the prime `p`. -/
def lpfCount (p : ℕ) : ℕ :=
  ((Finset.Icc 1 (p ^ 3)).filter
    (fun k => p ∣ k ∧ ∀ q ∈ Finset.range p, q.Prime → ¬ q ∣ k)).card

/-- A250474(n): number of times prime(n) occurs as the least prime factor among 1 .. prime(n)^3. -/
noncomputable def A250474 (n : ℕ) : ℕ := lpfCount (prime n)

/-- A251723(n) = A250474(n+1) - A250474(n). -/
noncomputable def A251723 (n : ℕ) : ℤ := (A250474 (n + 1) : ℤ) - A250474 n

/-- A251719(n): the least k ≥ 1 such that A250474(k) > n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ n < A250474 k}

theorem main :
    (∀ n, 1 ≤ n → A250474 n < A250474 (n + 1)) →
      ((∀ n, 1 ≤ n → a n ≤ a (n + 1)) ∧ (∀ m, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m)) ∧
      (a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧
        ∀ n, 1 ≤ n → a (A250474 n) = n + 1 ∧
          ∀ m, 1 ≤ m → m < A250474 n → a m ≠ n + 1) ∧
      (∀ n, 2 ≤ n → ({m : ℕ | 1 ≤ m ∧ a m = n}.ncard : ℤ) = A251723 (n - 1)) := by
  sorry

end OMA.S_oeis_a251719
