import Mathlib

/-!
# OEIS A338968: Largest prime concatenating a 1-digit, 2-digit, ..., n-digit prime

Source: https://oeis.org/A338968
Credit: Sudharsan Rajendiran

A338968(n) is the largest prime whose decimal expansion is the concatenation of a 1-digit prime,
a 2-digit prime, ..., and an `n`-digit prime. The entry states two conjectures (Bernard Schott):
it is plausible that `a(n)` always exists and begins with 7; and for `n ≥ 3`, `a(n)` is the
concatenation of the largest `k`-digit primes A003618(k) for `1 ≤ k ≤ n-1`, followed by an
`n`-digit prime that is less than A003618(n). We state both as a conjunction.

Conventions: `cat l` concatenates the decimal expansions of the list `l`; `S n` is the set of
primes `cat [f 1, ..., f n]` with each `f k` a `k`-digit prime; `a(n)` is the greatest element of
`S n` (`IsGreatest`). `L k` is the largest `k`-digit prime (A003618), defined as the largest prime
`≤ 10^k - 1`. Begins with 7 means the most significant decimal digit is 7. The definitions
reproduce `a(1), ..., a(7)` and the conjectures hold there (checked numerically).
-/

namespace OMA.S_oeis_a338968

/-- Concatenation of the decimal expansions of the numbers in `l`, in order. -/
def cat (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0

/-- The primes formed by concatenating a `1`-digit, `2`-digit, ..., `n`-digit prime. -/
def S (n : ℕ) : Set ℕ :=
  {N : ℕ | N.Prime ∧ ∃ f : ℕ → ℕ,
    (∀ k, 1 ≤ k → k ≤ n → (f k).Prime ∧ 10 ^ (k - 1) ≤ f k ∧ f k < 10 ^ k) ∧
      N = cat ((List.range' 1 n).map f)}

/-- A003618(k): the largest `k`-digit prime (for `k ≥ 1`). -/
def L (k : ℕ) : ℕ := Nat.findGreatest Nat.Prime (10 ^ k - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ N, IsGreatest (S n) N ∧ (Nat.digits 10 N).getLast? = some 7) ∧
    ∀ n : ℕ, 3 ≤ n → ∃ q : ℕ, q.Prime ∧ 10 ^ (n - 1) ≤ q ∧ q < L n ∧
      IsGreatest (S n) (cat ((List.range' 1 (n - 1)).map L ++ [q])) := by
  sorry

end OMA.S_oeis_a338968
