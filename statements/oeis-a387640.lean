import Mathlib

/-!
# OEIS A387640: A387523(n) is the a(n)-th prime

Source: https://oeis.org/A387640
Credit: Sudharsan Rajendiran

A386482 is defined by `a(1) = 1`, `a(2) = 2`; thereafter `a(n)` is the greatest number `k < a(n-1)`
not already used with `gcd(k, a(n-1)) > 1`, or, if no such `k` exists, the smallest number
`k > a(n-1)` not already used with `gcd(k, a(n-1)) > 1`. A387523 lists the primes in the order in
which they first divide a term of A386482, and A387640(n) is the index `m` with
`A387523(n) = prime(m)`. A387523 conjectures that for every prime `p > 2` the first term of A386482
divisible by `p` is `2p`. The entry A387640 states: if that conjecture is true, then A387640 is
self-inverse. We state this implication: under the conjecture, `A387640(n) = m` implies
`A387640(m) = n` for all `n, m ≥ 1`.

Conventions: numbers are positive integers; A386482 is indexed from 1. `firstIdx p` is the least
index `k ≥ 1` with `p ∣ A386482(k)`. The primes that divide some term are ordered by `firstIdx`
(several new primes in the same term, which the conjecture rules out for odd primes, are ordered
by size, as in the data). `Rank p r` says `p` is such a prime with exactly `r` such primes before
it, i.e. `A387523(r+1) = p`. `Nat.nth Nat.Prime (m - 1)` is the `m`-th prime.
-/

namespace OMA.S_oeis_a387640

/-- The next term of A386482 after the list `l` of terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  let h := l.headD 0
  let g := Nat.findGreatest (fun k => 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k h) (h - 1)
  if g ≠ 0 then g else sInf {k : ℕ | h < k ∧ k ∉ l ∧ 1 < Nat.gcd k h}

/-- `terms k = [A386482(k+2), ..., A386482(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A386482(n) for `n ≥ 1`. -/
noncomputable def A386482 (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- `p` divides some term of A386482. -/
def Appears (p : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ p ∣ A386482 k

/-- The least index `k ≥ 1` with `p ∣ A386482(k)`. -/
noncomputable def firstIdx (p : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ p ∣ A386482 k}

/-- `Rank p r`: `p` is the `(r+1)`-th prime in order of first division, i.e. `A387523(r+1) = p`. -/
def Rank (p r : ℕ) : Prop :=
  p.Prime ∧ Appears p ∧
    Set.ncard {q : ℕ | q.Prime ∧ Appears q ∧
      (firstIdx q < firstIdx p ∨ (firstIdx q = firstIdx p ∧ q < p))} = r

/-- The conjecture of A387523. -/
def ConjA387523 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → p ∣ A386482 n →
    (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ A386482 m) → A386482 n = 2 * p

/-- If the conjecture of A387523 holds, then A387640 is self-inverse:
`A387640(n) = m` (i.e. `A387523(n) = prime(m)`) implies `A387640(m) = n`. -/
theorem main : ConjA387523 →
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → Rank (Nat.nth Nat.Prime (m - 1)) (n - 1) →
      Rank (Nat.nth Nat.Prime (n - 1)) (m - 1) := by
  sorry

end OMA.S_oeis_a387640
