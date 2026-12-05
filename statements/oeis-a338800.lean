import Mathlib

/-!
# A338800: Smallest number that is the sum of two distinct n-th powers of primes in two different ways.

Source: https://oeis.org/A338800
Credit: @sobrien032

Definition (Ilya Gutkovskiy, 2020; revision 23; offset 1,1). The index `n` starts at 1 and is
the exponent. A prime representation of a value `t` is an unordered pair of distinct
natural primes, recorded as `p < q`, with `p ^ n + q ^ n = t`. Two different ways means
two different such pairs. Since `n ≥ 1`, distinct prime bases give distinct powers.
The predicate `a n t` means that `t` is the least value with two such representations
at an index `n ≥ 1`. Thus `a n` has no value if there is no such sum. The secondary
offset is also 1 because the first listed term, `a(1) = 16`, already exceeds 1.

The Lander–Parkin–Selfridge conjecture quantifies over positive exponents and two nonempty
finite lists of positive integer bases. Each list entry contributes one term, so repeats on
one side contribute with multiplicity. The lists have no base in common across the two sides.
If their sums of like powers agree, the total number of terms is at least the exponent.

For the conclusion about arbitrary positive integers, a representation is recorded as
`0 < x ≤ y`. This allows equal bases and identifies the two orders of a pair.

Robert Israel's comment (November 13, 2020):
"The Lander, Parkin, and Selfridge conjecture implies that for n >= 5 a number can be the sum of two n-th powers of positive integers in at most one way, and in particular that a(n) does not exist for n >= 5."
-/

namespace OMA.S_oeis_a338800

/-- Equal sums of positive powers with disjoint bases have at least `k` terms in total. -/
def LanderParkinSelfridge : Prop :=
  ∀ (k : ℕ) (xs ys : List ℕ), 0 < k → xs ≠ [] → ys ≠ [] →
    (∀ x ∈ xs, 0 < x) → (∀ y ∈ ys, 0 < y) →
    (∀ x ∈ xs, x ∉ ys) →
    (xs.map (fun x => x ^ k)).sum = (ys.map (fun y => y ^ k)).sum →
    k ≤ xs.length + ys.length

/-- Two different unordered representations, each with two distinct prime bases. -/
def HasTwoPrimeRepresentations (n t : ℕ) : Prop :=
  ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    p < q ∧ r < s ∧ (p, q) ≠ (r, s) ∧
    p ^ n + q ^ n = t ∧ r ^ n + s ^ n = t

/-- The graph of A338800, with `t` the least qualifying sum at exponent `n ≥ 1`. -/
def a (n t : ℕ) : Prop :=
  1 ≤ n ∧ IsLeast {s : ℕ | HasTwoPrimeRepresentations n s} t

/-- Positive-integer representations are unique and A338800 has no term for `n ≥ 5`. -/
theorem main : LanderParkinSelfridge → ∀ n : ℕ, 5 ≤ n →
    (∀ x y u v : ℕ, 0 < x → x ≤ y → 0 < u → u ≤ v →
      x ^ n + y ^ n = u ^ n + v ^ n → x = u ∧ y = v) ∧
    (¬ ∃ t, a n t) := by
  sorry

end OMA.S_oeis_a338800
