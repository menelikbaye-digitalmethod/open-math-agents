import Mathlib

/-!
# A365078: Least divisor `d` of `prime(n)#` with `prime(n)# / d + 1` prime.

Source: https://oeis.org/A365078
Name: `a(n)` is the least divisor `d` of `prime(n)#` such that
`prime(n)# / d + 1` is prime, where `p#` denotes the product of all primes
`<= p`.

Conjecture: `a(n) < 2 * prime(n)`.
No even divisor can occur in this search: for `n >= 2`, `prime(n)#` has exactly
one factor `2`, so an even divisor `d` makes `prime(n)# / d` odd and hence
`prime(n)# / d + 1` an even number larger than `2`.  Thus the definition below,
which ranges over all positive divisors, agrees with the OEIS program, which
steps through odd candidates.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces the first 20 listed
terms `1, 1, 1, 1, 1, 5, 5, 3, 13, 3, 1, 7, 11, 23, 7, ...`, and the bound
`a(n) < 2 * prime(n)` holds for those terms.  The body stays `sorry`; a person
reviews the translation before merging.
-/

namespace OMA.S_oeis_a365078

/-- `nthPrime n` is the `n`-th prime, so `nthPrime 1 = 2`. -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- `primorialFun n` is the product of the first `n` primes, i.e. `prime(n)#`. -/
noncomputable def primorialFun (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).prod (fun i => nthPrime i)

/-- `goodDiv d n` says that `d` divides `primorialFun n` and
`primorialFun n / d + 1` is prime. -/
def goodDiv (d n : ℕ) : Prop :=
  d ∣ primorialFun n ∧ Nat.Prime (primorialFun n / d + 1)

/-- `a365078 n` is the least divisor `d` of `primorialFun n` with
`primorialFun n / d + 1` prime, or `0` if no such divisor exists. -/
noncomputable def a365078 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ d, goodDiv d n then Nat.find h else 0

/-- Conjecture: whenever such a divisor exists, it is smaller than twice the
`n`-th prime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → (∃ d : ℕ, goodDiv d n) →
      a365078 n < 2 * nthPrime n := by
  sorry

end OMA.S_oeis_a365078
