import Mathlib

/-!
# A330433: Numbers k such that if there is a prime partition of k with least part p, then there exists at least one other prime partition of k with least part p.

Source: https://oeis.org/A330433
Credit: @jagraj28

Source comment (OEIS A330433, unsigned comment in the entry authored by David James Sycamore, Mar 01 2020):
  If k is prime then [k] is the only prime partition of k with least part k, and therefore k
  cannot be in this sequence. If k > 2 is even, then (assuming the validity of Goldbach's
  conjecture) there is a prime partition [p,q] of k (p <= q) in which p is the greatest possible
  least part and therefore no other partition of k is possible with least part p, so k is not a
  term. Therefore all terms of this sequence are odd composites.

Interpretation choices:
- A prime partition of k is a partition of k (Mathlib `Nat.Partition k`) all of whose parts are prime.
- A partition has least part p when p is one of its parts and every part is at least p.
- Terms are taken with k >= 2: for k = 0 (empty partition) and k = 1 (no prime partition) the
  defining condition holds vacuously, but these are not listed (the Maple program in the entry
  starts its search at k = 2).
- Goldbach's conjecture, which the comment assumes, is taken as a hypothesis in its usual strong
  form: every even n >= 4 is a sum of two primes.
- Composite is stated as not prime (for k >= 2, which every term satisfies by definition).
-/

namespace OMA.S_oeis_a330433

/-- `π` is a prime partition of `k` with least part `p`. -/
def IsPrimePartitionWithLeast {k : ℕ} (π : Nat.Partition k) (p : ℕ) : Prop :=
  (∀ i ∈ π.parts, i.Prime) ∧ p ∈ π.parts ∧ ∀ i ∈ π.parts, p ≤ i

/-- `k` is a term of A330433: `k >= 2` and every least part `p` that occurs in some prime
partition of `k` occurs in at least one other prime partition of `k`. -/
def IsTerm (k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ p : ℕ, ∀ π : Nat.Partition k, IsPrimePartitionWithLeast π p →
    ∃ π' : Nat.Partition k, π' ≠ π ∧ IsPrimePartitionWithLeast π' p

/-- Assuming Goldbach's conjecture, all terms of A330433 are odd composites. -/
theorem main :
    (∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
    ∀ k : ℕ, IsTerm k → Odd k ∧ ¬ k.Prime := by
  sorry

end OMA.S_oeis_a330433
