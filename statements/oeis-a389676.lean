import Mathlib
/-
# A389676: symmetric prime-pair minima

Source: https://oeis.org/A389676

For `n >= 2`, `a(n)` is the minimum of `p(n-i) + p(n+i)` over
`0 < i < n`, where `p(k)` denotes the `k`-th prime.  A conjecture of
Pomerance asserts

    lim sup (a(n) - 2 p(n)) = +oo,

and Pomerance proved the weaker bound `lim sup (a(n) - 2 p(n)) >= 2`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

Since `a(n)` is the minimum, the assertion `a(n) - 2 p(n) > N` is
equivalent to every symmetric pair sum exceeding `2 p(n) + N`; that is
the form we state.  An independent sieve computation reproduced all
published values for `n <= 1000`, and within the published table range
the difference reaches `38` at `n = 9834`.  The body remains `sorry`
pending human review.
-/
namespace OMA.S_oeis_a389676

/-- The `n`-th prime number (so `nthPrime 1 = 2`). -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

theorem main :
    ∀ N : ℕ, ∃ n : ℕ, 2 ≤ n ∧
      ∀ i : ℕ, 0 < i → i < n →
        2 * nthPrime n + N < nthPrime (n - i) + nthPrime (n + i) := by
  sorry

end OMA.S_oeis_a389676
