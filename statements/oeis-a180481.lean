import Mathlib

/-!
# A180481: Prime `q > prime(n)` making four companion expressions prime.

Source: https://oeis.org/A180481
Name: for `p = prime(n)`, `a(n)` is the smallest prime `q > p` such that
`p*(q-p)+q`, `p*(q-p)-q`, `q*(q-p)+p` and `q*(q-p)-p` are simultaneously
prime, or `0` if no such `q` exists.

Conjecture: `a(n) > 0` for all `n`; it is also conjectured that
`a(n) = prime(n+1)` for infinitely many `n`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces the listed terms
`11, 23, 11, 67, 3119, 19, 941, 739, 29, 41, 79, 127, 5507, 1399, 191,
56873, ...` for `n = 1..20`.  The body stays `sorry`; a person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a180481

/-- `nthPrime n` is the `n`-th prime. -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- `goodQ p q` says that `q > p` is prime and the four companion numbers of
A180481 are prime. -/
def goodQ (p q : ℕ) : Prop :=
  Nat.Prime q ∧ p < q ∧ Nat.Prime (p * (q - p) + q) ∧
    Nat.Prime (p * (q - p) - q) ∧ Nat.Prime (q * (q - p) + p) ∧
    Nat.Prime (q * (q - p) - p)

/-- `a180481 n` is the least prime `q > nthPrime n` with `goodQ`, or `0` if no
such `q` exists. -/
noncomputable def a180481 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ q, goodQ (nthPrime n) q then Nat.find h else 0

/-- Conjecture: for every `n >= 1` such a prime `q` exists. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → a180481 n ≠ 0 := by
  sorry

end OMA.S_oeis_a180481
