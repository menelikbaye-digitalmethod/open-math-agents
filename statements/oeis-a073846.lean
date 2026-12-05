import Mathlib

/-!
# A073846: a(1) = 1; thereafter, every even-indexed term is prime and every odd-indexed term is composite.

Source: https://oeis.org/A073846
Credit: @haibaoseal

The entry is the interleaving of the primes and the nonprimes (offset 1; the data begin
`1, 2, 4, 3, 6, 5, 8, 7, 9, 11, ...`).  Its FORMULA (Reinhard Zumkeller, Jan 29 2014) states
`a(2n) = A000040(n)` (the `n`-th prime) and `a(2n-1) = A018252(n)` (the `n`-th nonprime,
i.e. `1` together with the composite numbers, which makes `a(1) = 1`).

`nthPrime n` is the `n`-th prime (1-indexed) and `nthNonprime n` the `n`-th nonprime
(1-indexed), and `main` states the two interleaving identities for every `n >= 1`.

The entry's further comments (the `R#(n)` rocket sequences by Chayim Lowen and the cycle
list by Michel Marcus) are empirical observations without precise statements and are not
formalized here.
-/

namespace OMA.S_oeis_a073846

/-- The `n`-th prime, 1-indexed (`A000040`). -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The `n`-th nonprime, 1-indexed: `1` together with the composite numbers (`A018252`). -/
noncomputable def nthNonprime (n : ℕ) : ℕ := Nat.nth (fun k => ¬ Nat.Prime k) (n - 1)

/-- OEIS A073846: primes and nonprimes interleaved. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n % 2 = 1 then nthNonprime ((n + 1) / 2) else nthPrime (n / 2)

/-- The entry's formula: even positions carry the primes, odd positions the nonprimes. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      a (2 * n) = nthPrime n ∧ a (2 * n - 1) = nthNonprime n := by
  sorry

end OMA.S_oeis_a073846
