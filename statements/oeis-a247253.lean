import Mathlib

/-!
# OEIS A247253: first differences of the prime indices in the Yellowstone permutation

Source: https://oeis.org/A247253
Credit: @lightsmite

A098550 is the Yellowstone permutation: `A098550(n) = n` for `n ≤ 3`, and for `n > 3`, `A098550(n)`
is the smallest number not occurring earlier having a common factor with `A098550(n-2)` but none
with `A098550(n-1)`. A251239(n) is the index at which the n-th prime appears in A098550 (every
prime is known to appear), and A247253(n) = A251239(n+1) - A251239(n).
Reinhard Zumkeller (Dec 2014), Conjecture 1: "a(n) > 0, since presumably primes occur in A098550 in
natural order" (also Conjecture 8 of A098550, N. J. A. Sloane: the primes appear in their natural
order; not yet proved).

Formalization notes: A098550 is 1-based and built as a list (`terms k` holds the first `k + 3`
terms, newest first); terms are positive integers. `idx p` is the least index `i ≥ 1` with
`A098550(i) = p`, i.e. A251239 at the prime `p`; `Nat.nth Nat.Prime (n - 1)` is the n-th prime.
A247253(n) > 0 is stated as `idx (prime n) < idx (prime (n+1))` for every `n ≥ 1`, which avoids
ℕ subtraction. The definitions reproduce the first 21 terms of A251239 (checked numerically on the
first 20000 terms of A098550), hence the listed data of A247253.
-/

namespace OMA.S_oeis_a247253

/-- The next Yellowstone term after the list `L` (newest first): the least positive `m` not in `L`
with `gcd(m, L[0]) = 1` and `gcd(m, L[1]) > 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (L.getD 0 0) = 1 ∧ 1 < Nat.gcd m (L.getD 1 0)}

/-- The first `k + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A098550(n), the Yellowstone permutation (offset 1). -/
noncomputable def yellowstone (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- The index at which `p` appears in A098550 (A251239 at `p`). -/
noncomputable def idx (p : ℕ) : ℕ := sInf {i : ℕ | 1 ≤ i ∧ yellowstone i = p}

theorem main : ∀ n : ℕ, 1 ≤ n →
    idx (Nat.nth Nat.Prime (n - 1)) < idx (Nat.nth Nat.Prime n) := by
  sorry

end OMA.S_oeis_a247253
