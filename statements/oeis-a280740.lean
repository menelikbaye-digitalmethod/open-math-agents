import Mathlib

/-!
# OEIS A280740: smallest missing number after each term of the cup-of-coffee sequence A280864

Source: https://oeis.org/A280740
Credit: Sudharsan Rajendiran

Let `S = A280864` be the lexicographically earliest infinite sequence of distinct positive terms
such that, for any prime `p`, any run of consecutive multiples of `p` has length exactly 2.
A280740(n) (offset 1) is the smallest positive number not among `S(1), ..., S(n)`. N. J. A. Sloane
conjectured (Jan 2017; checked by Lars Blomberg for `n` up to 10^7) that, except for the four terms
equal to 25, A280740(n) is always a prime, and that all the primes appear, in their natural order.
We state this as a conjunction: exactly four indices `n ≥ 1` have `a(n) = 25`; every other term is
prime; every prime occurs as a term; and prime terms occur in increasing order.

Conventions: sequences are indexed from `1` and padded with `f 0 = 0`. A run of multiples of `p` has
length exactly 2 iff every term divisible by `p` has exactly one neighbor (among the existing
neighbors, so `S(1)` has only `S(2)`) that is also divisible by `p`. `S` is characterized by the
lexicographically earliest property: each `S(n)` is the least value that some valid infinite
sequence agreeing with `S` before `n` takes at `n`; the claim is stated for every such `S`.
-/

namespace OMA.S_oeis_a280740

/-- `f` (indexed from `1`, with `f 0 = 0`) is an infinite sequence of distinct positive terms in
which, for every prime `p`, every run of consecutive multiples of `p` has length exactly 2. -/
def Valid (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → f i = f j → i = j) ∧ (∀ n : ℕ, 1 ≤ n → 0 < f n) ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 1 ≤ n → p ∣ f n →
      ((2 ≤ n ∧ p ∣ f (n - 1)) ↔ ¬ p ∣ f (n + 1))

/-- `S` is the lexicographically earliest valid sequence (A280864). -/
def IsLexEarliest (S : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, S n = sInf {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = S i) ∧ f n = v}

/-- A280740(n) for the sequence `S`: the smallest positive number not among `S(1), ..., S(n)`. -/
noncomputable def r (S : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → S j ≠ m}

theorem main :
    ∀ S : ℕ → ℕ, IsLexEarliest S →
      {n : ℕ | 1 ≤ n ∧ r S n = 25}.ncard = 4 ∧
      (∀ n : ℕ, 1 ≤ n → r S n ≠ 25 → (r S n).Prime) ∧
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ r S n = p) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → (r S m).Prime → (r S n).Prime → r S m ≤ r S n) := by
  sorry

end OMA.S_oeis_a280740
