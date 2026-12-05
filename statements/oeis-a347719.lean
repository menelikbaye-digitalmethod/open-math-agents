import Mathlib

/-!
# OEIS A347719: least prime(n)-rough local maximum of the divisor function

Source: https://oeis.org/A347719
Credit: Sudharsan Rajendiran

A347719(n), `n ≥ 1`, is the smallest `prime(n)`-rough number `k` (no prime factor smaller than
`prime(n)`) that has more divisors than `k - 1` and more divisors than `k + 1`, i.e.
`d(k-1) < d(k) > d(k+1)`. Jon E. Schoenfield conjectured (Sep 2021) that no term is the product of
more than 4 prime factors counted with multiplicity; we state `Ω(a(n)) ≤ 4` for all `n ≥ 1`.

Conventions: `prime(n)` is `Nat.nth Nat.Prime (n - 1)`; `d` is `(Nat.divisors k).card`; `Ω` is
`ArithmeticFunction.cardFactors`. We require `2 ≤ k` (for `k = 1` the condition fails anyway). The
least element is `sInf` (which would be `0` for an empty set, a case the OEIS entry does not
consider); the definition reproduces the OEIS data terms checked.
-/

namespace OMA.S_oeis_a347719

/-- `k` is `prime(n)`-rough and a strict local maximum of the number of divisors. -/
def Good (n k : ℕ) : Prop :=
  2 ≤ k ∧ (∀ p : ℕ, p.Prime → p ∣ k → Nat.nth Nat.Prime (n - 1) ≤ p) ∧
    (k - 1).divisors.card < k.divisors.card ∧ (k + 1).divisors.card < k.divisors.card

/-- A347719(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | Good n k}

theorem main : ∀ n : ℕ, 1 ≤ n → ArithmeticFunction.cardFactors (a n) ≤ 4 := by
  sorry

end OMA.S_oeis_a347719
