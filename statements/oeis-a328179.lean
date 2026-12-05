import Mathlib

/-!
# A328179: Number of distinct primes required to satisfy the Strong Goldbach Conjecture for all even numbers <= 2n.

Source: https://oeis.org/A328179
Credit: @sobrien032

Definition (Marcin Barylski, 2019; offset 1): a(n) is the least cardinality of a
finite set of primes whose two-term sums cover every even integer from 4 through
2n, inclusive. The same set serves the whole interval. A prime may be used twice
in a sum, as in 4 = 2 + 2, and each distinct prime counts once in the set.

The first term is a(1) = 0 because the empty set covers the empty interval.
The second field of the OEIS offset `1,3` records that the third term is the
first to exceed 1. The definition uses the natural-number infimum, with value 0
if the set of feasible cardinalities is empty. Under Strong Goldbach a cover
exists at every index.

The definition follows the entry's title and worked examples. Some displayed
terms disagree with this covering definition, including the listed 7 at n = 17,
where the minimum for covering 4 through 34 is 8.

"The Strong Goldbach Conjecture asserts that all positive even integers >=4 can be expressed as the sum of two primes."
"If the Strong Goldbach Conjecture is true, then a(n) > 0 for all n > 1 and a(n) <= a(n+1) for all n."
-/

namespace OMA.S_oeis_a328179

/-- Every even natural number at least 4 is the sum of two primes. -/
def StrongGoldbach : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

/-- A finite prime set covers the even integers from 4 through 2n. -/
def Covers (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ p ∈ s, Nat.Prime p) ∧
    ∀ m : ℕ, 4 ≤ m → m ≤ 2 * n → Even m →
      ∃ p ∈ s, ∃ q ∈ s, p + q = m

/-- The least cardinality of a covering prime set, with 0 for an empty family. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ s : Finset ℕ, Covers n s ∧ s.card = k}

theorem main : StrongGoldbach →
    (∀ n : ℕ, 1 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1)) := by
  sorry

end OMA.S_oeis_a328179
