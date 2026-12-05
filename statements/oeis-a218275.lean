import Mathlib

/-!
# OEIS A218275: smallest n-isolated prime

Source: https://oeis.org/A218275
Credit: Sudharsan Rajendiran

For `n ≥ 2`, a prime `p` is called `n`-isolated if there is no other prime in the interval
`[n * prevprime(p/n), n * nextprime(p/n)]`; A218275(n) is the smallest `n`-isolated prime, or `0`
if there is none (offset 2). Vladimir Shevelev conjectured (Nov 2012): 1) `a(n) > 0`; 2) `a(n)/n`
is between `2` and `3` or between the smaller and larger member of a twin prime pair. We state both,
as a conjunction: 1) for every `n ≥ 2` an `n`-isolated prime exists; 2) for every `n ≥ 2`, if `p` is
the least `n`-isolated prime and `q < p/n < r` are the consecutive primes around `p/n`, then
`(q, r) = (2, 3)` or `r = q + 2`.

Conventions: `Iso n p` says that `p` is prime and that there are consecutive primes `q < r` (no
prime strictly between them) with `n q < p < n r` (so `q = prevprime(p/n)`, `r = nextprime(p/n)`;
for `n ≥ 2` and `p` prime `p/n` is not itself a prime unless `p = n`, which has no `q`), such that
every prime `m` with `n q ≤ m ≤ n r` equals `p`. This matches the Mathematica program of the entry
and reproduces the data `5, 7, 11, 89, 359, 211, ...`. The pair `(q, r)` is determined by `p`.
-/

namespace OMA.S_oeis_a218275

/-- `q < r` are consecutive primes. -/
def Consec (q r : ℕ) : Prop := q.Prime ∧ r.Prime ∧ q < r ∧ ∀ s : ℕ, s.Prime → ¬ (q < s ∧ s < r)

/-- `p` is an `n`-isolated prime, with `q = prevprime(p/n)` and `r = nextprime(p/n)`. -/
def IsoWith (n p q r : ℕ) : Prop :=
  p.Prime ∧ Consec q r ∧ n * q < p ∧ p < n * r ∧
    ∀ m : ℕ, m.Prime → n * q ≤ m → m ≤ n * r → m = p

/-- `p` is an `n`-isolated prime. -/
def Iso (n p : ℕ) : Prop := ∃ q r : ℕ, IsoWith n p q r

/-- Conjectures 1) and 2) of the entry. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, Iso n p) ∧
    (∀ n p q r : ℕ, 2 ≤ n → IsLeast {x : ℕ | Iso n x} p → IsoWith n p q r →
      (q = 2 ∧ r = 3) ∨ r = q + 2) := by
  sorry

end OMA.S_oeis_a218275
