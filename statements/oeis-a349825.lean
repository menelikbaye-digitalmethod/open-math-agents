import Mathlib

/-!
# OEIS A349825: trajectories of x -> Omega(x) * sopfr(x)

Source: https://oeis.org/A349825
Credit: Sudharsan Rajendiran

A349825(n) is the number of steps when `x -> A349824(x)` is iterated starting at `n` needed to reach a
fixed point or 28, or -1 if the trajectory increases for ever or ends in a nontrivial loop other
than (28, 33) (offset 0). The entry records the conjecture below, which says that the value -1
never occurs.
Let `f = A349824`, i.e. `f(0) = 0` and, for `n ≥ 1`, `f(n)` = (number of prime factors of `n`,
counted with repetition) * (sum of prime factors of `n`, counted with repetition); so `f(1) = 0`.
It is conjectured (Mike Klein) that every trajectory of `x -> f(x)` eventually reaches one of the
fixed points {primes union 0, 27, 30} or the loop (28, 33). We state: for every `n` there is `k`
with `f^[k] n` prime or in `{0, 27, 30, 28, 33}` (reaching `28` or `33` means entering the loop,
since `f(28) = 33` and `f(33) = 28`).

Conventions: the prime factors with repetition are `Nat.primeFactorsList n`; its length is the
number of prime factors and its sum is the sum of prime factors (both `0` for `n = 1`).
-/

namespace OMA.S_oeis_a349825

/-- A349824: `f(n) = Ω(n) · sopfr(n)`, with `f(0) = 0`. -/
def f (n : ℕ) : ℕ := (Nat.primeFactorsList n).length * (Nat.primeFactorsList n).sum

theorem main :
    ∀ n : ℕ, ∃ k : ℕ, (f^[k] n).Prime ∨ f^[k] n ∈ ({0, 27, 30, 28, 33} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a349825
