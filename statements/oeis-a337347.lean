import Mathlib

/-!
# A337347: Fibonacci-like sequence of primes with prime corrections

Source: https://oeis.org/A337347
-- Credit: @julianibarz

Statement:
a(n) = a(n-2) + a(n-1) if that sum is prime. Otherwise,
a(n) = a(n-2) + a(n-1) + prime(m-1) + prime(m-2) + ... + prime(s), where
a(-1) = a(0) = prime(0) = 1, m = pi(a(n-2)), and s = max(0, 1, 2, ..., m-1)
such that the sum is prime.
Conjecture (Ya-Ping Lu, Apr 02 2025): This sequence is infinite.

Conventions:
- Offset 1; a(-1) = a(0) = 1 are anchors. The state after step n is the pair
  (a(n-1), a(n)); `state 0 = some (1, 1)`.
- prime(0) = 1 and prime(k) is the k-th prime for k >= 1, so prime(0), ..., prime(m)
  with m = pi(x) is the list `primeList x`, and the possible addends are
  prime(m-1), prime(m-2), ..., prime(0) in this order (`addends x`).
- With x = a(n-2), y = a(n-1), the candidate sums are x + y plus the first j addends,
  j = 0, 1, ..., m. Taking s maximal means taking the first prime candidate, as in the
  Python program of the entry. If no candidate is prime, the sequence stops
  (`next` returns `none`), matching the exit in the Python program.
- The sequence is infinite means the construction never stops: every a(n) exists.
-/

namespace OMA.S_oeis_a337347

/-- The list prime(0), prime(1), ..., prime(pi(x)) with the convention prime(0) = 1. -/
def primeList (x : ℕ) : List ℕ := 1 :: (List.range (x + 1)).filter Nat.Prime

/-- The addends prime(m-1), prime(m-2), ..., prime(0), where m = pi(x). -/
def addends (x : ℕ) : List ℕ := ((primeList x).take (Nat.primeCounting x)).reverse

/-- Candidate sums x + y + prime(m-1) + ... + prime(m-j), for j = 0, 1, ..., m. -/
def candidates (x y : ℕ) : List ℕ :=
  (List.range ((addends x).length + 1)).map fun j => x + y + ((addends x).take j).sum

/-- The next term from x = a(n-2) and y = a(n-1): the first prime candidate, if any. -/
def next (x y : ℕ) : Option ℕ := (candidates x y).find? fun t => decide (Nat.Prime t)

/-- `state n = some (a(n-1), a(n))`, or `none` if the construction has stopped. -/
def state : ℕ → Option (ℕ × ℕ)
  | 0 => some (1, 1)
  | n + 1 => (state n).bind fun p => (next p.1 p.2).map fun z => (p.2, z)

/-- a(n) for n >= 1 (and the anchor a(0) = 1), or `none` if it does not exist. -/
def a (n : ℕ) : Option ℕ := (state n).map Prod.snd

theorem main : ∀ n : ℕ, ∃ v : ℕ, a n = some v := by
  sorry

end OMA.S_oeis_a337347
