import Mathlib

/-!
# A236568: primes p with prime(p+2)+2 prime, and the A236566 conjectures

Source: https://oeis.org/A236568
Credit: @prbuckley

A236568 lists the primes p for which prime(p+2)+2 is also prime (here prime(n)
is the n-th prime with prime(1)=2). A comment points to the conjectures of
Zhi-Wei Sun recorded on A236566, which use this same auxiliary condition.

Let a(n) be the number of ordered ways to write 2n = p+q with p, q, and
prime(p+2)+2 all prime. Conjecture (i): a(n)>0 for every n>2. Conjecture (ii):
every integer n>30 can be written as 2n+1 = 2p+q with p, q, and prime(p+2)+2
all prime.
-/

namespace OMA.S_oeis_a236568

/-- The `n`-th prime with `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Number of ordered ways to write `2n = p + q` with `p`, `q`, and
`prime (p + 2) + 2` all prime. -/
noncomputable def ways (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1)).filter
    (fun p => p.Prime ∧ (2 * n - p).Prime ∧ (prime (p + 2) + 2).Prime)).card

/-- The two A236566 conjectures associated with this sequence. -/
theorem main :
    (∀ n : ℕ, 2 < n → 0 < ways n) ∧
    (∀ n : ℕ, 30 < n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧
        (prime (p + 2) + 2).Prime) := by
  sorry

end OMA.S_oeis_a236568
