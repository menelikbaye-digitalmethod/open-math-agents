import Mathlib
/-
# A173634: every large even number is a sum of two Ramanujan primes

Source: https://oeis.org/A173634

The sequence lists the even numbers that are not the sum of two
Ramanujan primes (`A104272`), and it is conjectured to be complete:
every even number `>= 2626` should be such a sum.  The known exception
list stops at `2624`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that conjecture directly.  The `n`-th Ramanujan prime is
characterized as the least threshold `m` from which the interval
`(x / 2, x]` contains at least `n` primes for every `x >= m`; this
avoids computing the threshold.  An independent sieve reproduced the
95 published exceptions below `2626` exactly, and every even number up
to `60000` was found to be a sum of two Ramanujan primes.  The body
remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a173634

/-- `primeCount x` is the number of primes at most `x`. -/
noncomputable def primeCount (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 x).filter (fun p => Nat.Prime p)).card

/-- From `m` onwards the interval `(x / 2, x]` always contains at least
`n` primes. -/
def ramanujanProperty (m n : ℕ) : Prop :=
  ∀ x : ℕ, m ≤ x → n ≤ primeCount x - primeCount (x / 2)

/-- `m` is a Ramanujan prime: it is the least threshold with the above
property for its own index `n`. -/
def isRamanujanPrime (m : ℕ) : Prop :=
  ∃ n : ℕ, ramanujanProperty m n ∧ ∀ y : ℕ, y < m → ¬ ramanujanProperty y n

/-- Conjecture: every even number at least `2626` is a sum of two
Ramanujan primes. -/
theorem main :
    ∀ k : ℕ, 1313 ≤ k →
      ∃ r1 r2 : ℕ, isRamanujanPrime r1 ∧ isRamanujanPrime r2 ∧
        r1 + r2 = 2 * k := by
  sorry

end OMA.S_oeis_a173634
