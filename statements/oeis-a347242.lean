import Mathlib

/-!
# OEIS A347242: no prime meets a larger-or-equal largest prime factor under x -> A000593(x)

Source: https://oeis.org/A347242
Credit: Sudharsan Rajendiran

A347242 lists the numbers `k` such that when iterating the map `x -> A000593(x)` (the sum of the odd
divisors of `x`) starting from `x = k`, at some point before `1` is reached a term is encountered
whose largest prime factor is at least as large as the largest prime factor A006530(k) of `k`. As in
the PARI program of the entry, the terms examined are the iterates `f^[j] k` for `j ≥ 1`, each one
produced from a previous term that is still `> 1`. The entry states the conjecture that there are
no primes in this sequence (checked up to the `2^20`-th prime, 16290047). We state: for every prime
`p` and every `j ≥ 1` such that none of `f^[1] p, ..., f^[j-1] p` equals `1`, the largest prime
factor of `f^[j] p` is less than `p` (the largest prime factor of `p` itself).

Conventions: `f x = σ(odd part of x)`, which equals the sum of the odd divisors of `x`; the odd part
is `x / 2^(v_2 x)` with `v_2` given by `Nat.factorization x 2`. `gpf n` is the largest element of
`Nat.primeFactors n`, which is `0` for `n = 1` (A006530 uses `1` there; both are `< p`, so this does
not matter). If the orbit of `p` never reached `1`, the condition is imposed on all iterates.
-/

namespace OMA.S_oeis_a347242

/-- The greatest prime factor of `n` (`0` for `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- A000593: the sum of the odd divisors of `x`, i.e. `σ` of the odd part of `x`. -/
def f (x : ℕ) : ℕ := ArithmeticFunction.sigma 1 (x / 2 ^ (Nat.factorization x 2))

/-- Conjecture: no prime is in A347242. -/
theorem main :
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, 1 ≤ j → (∀ i, 1 ≤ i → i < j → f^[i] p ≠ 1) →
      gpf (f^[j] p) < p := by
  sorry

end OMA.S_oeis_a347242
