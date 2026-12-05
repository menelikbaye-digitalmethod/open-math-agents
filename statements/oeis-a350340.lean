import Mathlib

/-!
# OEIS A350340: Smallest k such that k^2 is an abelian order with precisely 2^n groups

Source: https://oeis.org/A350340
Credit: Sudharsan Rajendiran

A350340(n) (offset 0; data 1, 2, 35, 595, 13685, ...) is the smallest `k` such that `k^2` is an
abelian order (every group of that order is abelian) with precisely `2^n` groups. David A. Corneth
and Jianing Song conjectured (Jan 03 2022) that `lpf(a(n+1)) ≥ lpf(a(n))` for all `n`, where `lpf` is
the least prime factor.

Conventions: we use the elementary characterization given in the entry itself: a(n) is the smallest
number of the form `p_1 p_2 ... p_n` with the `p_i` distinct primes such that no `p_j^2 - 1` is
divisible by any `p_i`. (The entry explains why: an abelian order is cube-free, a square `k^2` of
that kind has `k` squarefree, and then there are `2^r` groups of order `k^2`, `r` the number of prime
factors of `k`.) The entry states that a(n) exists for all n. The least prime factor is
`Nat.minFac`, with `Nat.minFac 1 = 1` for `a(0) = 1`; the subtraction `q^2 - 1` is in `ℕ` with
`q ≥ 2`, so it is exact.
-/

namespace OMA.S_oeis_a350340

/-- `k` is a product of `n` distinct primes, none of which divides `q^2 - 1` for a prime factor `q`
of `k`. -/
def Good (n k : ℕ) : Prop :=
  Squarefree k ∧ k.primeFactors.card = n ∧
    ∀ p ∈ k.primeFactors, ∀ q ∈ k.primeFactors, ¬ p ∣ q ^ 2 - 1

/-- A350340(n): the smallest `k` that is `Good n k`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | Good n k}

theorem main : ∀ n : ℕ, Nat.minFac (a n) ≤ Nat.minFac (a (n + 1)) := by
  sorry

end OMA.S_oeis_a350340
