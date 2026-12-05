import Mathlib

/-!
# OEIS A360659: minimum sum of a completely multiplicative sign sequence of length n

Source: https://oeis.org/A360659
Credit: Sudharsan Rajendiran

A360659(n) (offset 0) is the minimum sum of a completely multiplicative sign sequence of length
`n`, i.e. of `S(1) + ... + S(n)` over sequences of `±1` with `S(ab) = S(a) S(b)`. The entry states
two conjectures:
1. for every `n ≥ 22` there exists a completely multiplicative sign sequence of length `n` with the
   minimal sum which has `+1`'s on initial primes and `-1`'s on the remaining primes (its
   subsequence on primes is `++...+--...-` for some number of `+1`'s);
2. `a(n) < A002819(n)` for `n > 20`, where A002819(n) is the sum of the sequence with every prime
   assigned `-1` (summatory Liouville function).
We state both, as a conjunction.

Conventions: a completely multiplicative sign sequence is determined by its values on primes;
for `s : ℕ → ℤ` with `s p = ±1` on primes, its value at `k` is
`val s k = ∏_{p ∣ k} s(p)^(v_p(k))` (so `val s 1 = 1`). `a n` is the `sInf` of the attainable sums
(a finite nonempty set of integers). `initSigns j` assigns `+1` exactly to the first `j` primes,
i.e. to the primes below `Nat.nth Nat.Prime j`.
-/

namespace OMA.S_oeis_a360659

/-- The completely multiplicative extension of the signs `s` on primes, evaluated at `k`. -/
def val (s : ℕ → ℤ) (k : ℕ) : ℤ := ∏ p ∈ k.primeFactors, s p ^ (k.factorization p)

/-- The sum of the sign sequence of length `n` determined by `s`. -/
def S (s : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, val s k

/-- A360659(n): the minimum sum over all completely multiplicative sign sequences of length `n`. -/
noncomputable def a (n : ℕ) : ℤ :=
  sInf {v : ℤ | ∃ s : ℕ → ℤ, (∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) ∧ S s n = v}

/-- Signs `+1` on the first `j` primes and `-1` on all other primes. -/
noncomputable def initSigns (j : ℕ) (p : ℕ) : ℤ := if p < Nat.nth Nat.Prime j then 1 else -1

theorem main :
    (∀ n : ℕ, 22 ≤ n → ∃ j : ℕ, S (initSigns j) n = a n) ∧
    (∀ n : ℕ, 20 < n → a n < S (fun _ => -1) n) := by
  sorry

end OMA.S_oeis_a360659
