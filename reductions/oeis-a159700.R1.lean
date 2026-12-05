import OMAStatements.S_oeis_a159700

/-!
# Reduction of OEIS A159700 (every 2n with n > 2104 is p + q with twin primes p < q - 2)

`OMA.S_oeis_a159700.main` states the conjecture of the entry. We split the range:

* `H1`: for 2104 < n ≤ 10000, 2n = p + q with p and q twin primes and p < q - 2. This is a finite
  computation; the step proof checks it in the Lean kernel (one witness p per n, tested against a
  bitset prime sieve).
* `H2`: the same for every n > 10000. This is the open part of the conjecture (a twin-prime
  strengthening of the binary Goldbach conjecture); the entry gives no proof, only data.
-/

namespace OMA.R_oeis_a159700_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2104 < n → n ≤ 10000 → 1 ≤ OMA.S_oeis_a159700.a n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → 1 ≤ OMA.S_oeis_a159700.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159700.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a159700_R1
