import Mathlib

/-!
# A285549: Smallest non-Carmichael weak pseudoprime to bases up to `prime(n)`.

Source: https://oeis.org/A285549
Name: `a(n)` is the smallest composite `k` such that `p^k == p (mod k)` for
every prime `p <= prime(n)`, and `k` is not a Carmichael number.

Conjecture: `lpf(a(n)) > prime(n)`, where `lpf` is the least prime factor.

Here a composite `k` is Carmichael exactly when `b^k == b (mod k)` for every
`b`, so "not Carmichael" is expressed by the failure of that condition.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces the listed terms
`341, 2701, 721801, 721801, ...` for `n = 1..4`; the least prime factors
`11, 37, 601, 601` exceed `prime(n) = 2, 3, 5, 7`.  The body stays `sorry`; a
person reviews the translation before merging.
-/

namespace OMA.S_oeis_a285549

/-- `nthPrime n` is the `n`-th prime. -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- `weakPseudoAllPrimes k n` says that `k` is composite and satisfies
`p^k == p (mod k)` for every prime `p <= nthPrime n`. -/
def weakPseudoAllPrimes (k n : ℕ) : Prop :=
  ¬ Nat.Prime k ∧ 2 ≤ k ∧
    ∀ p ∈ (Finset.Icc 1 (nthPrime n)).filter Nat.Prime, p ^ k % k = p % k

/-- `carmichaelLike k` says that every base passes the Fermat congruence; for
composite `k` this is exactly the Carmichael property. -/
def carmichaelLike (k : ℕ) : Prop :=
  ∀ b : ℕ, b ^ k % k = b % k

/-- `isTerm k n` says that `k` is the kind of number searched for by A285549:
a non-Carmichael weak pseudoprime to all primes up to `nthPrime n`. -/
def isTerm (k n : ℕ) : Prop :=
  weakPseudoAllPrimes k n ∧ ¬ carmichaelLike k

/-- `a285549 n` is the least such `k`, or `0` if none exists. -/
noncomputable def a285549 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, isTerm k n then Nat.find h else 0

/-- `leastPrimeFactor n` is the least prime dividing `n`, or `0` if there is
none. -/
noncomputable def leastPrimeFactor (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n then Nat.find h else 0

/-- Conjecture: the least prime factor of `a(n)` exceeds the `n`-th prime (the
statement also forces `a(n)` to exist, since `leastPrimeFactor 0 = 0`). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → leastPrimeFactor (a285549 n) > nthPrime n := by
  sorry

end OMA.S_oeis_a285549
