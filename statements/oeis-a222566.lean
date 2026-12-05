import Mathlib

/-!
# OEIS A222566: the prime graph G is connected (a tree)

Source: https://oeis.org/A222566
Credit: @max-otc

Claim: let g(p) be the least prime q > p such that 2*(p+1) - q is prime. The graph G on the primes
has an edge between p and q exactly when g(p) = q or g(q) = p. The conjecture is that G is connected.
Conventions: the graph is built on ℕ with `SimpleGraph.fromRel`, and edges only join primes, because g p is
either 0 or prime and an edge needs g p = q with q prime. Connectivity is stated as: any two primes are reachable.
Natural subtraction is truncated, which is harmless because a result of 0 is not prime.
Not stated here: that G is a tree (acyclicity is the 'clearly' part and follows from g p > p).
-/

namespace OMA.S_oeis_a222566

/-- g p = the least prime q > p with 2*(p+1) - q prime (sInf, 0 if none exists). -/
noncomputable def g (p : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ p < q ∧ (2 * (p + 1) - q).Prime}

/-- The graph on ℕ whose edges join a prime p to g p. -/
noncomputable def G : SimpleGraph ℕ :=
  SimpleGraph.fromRel (fun p q => p.Prime ∧ q.Prime ∧ g p = q)

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → (G).Reachable p q := by
  sorry

end OMA.S_oeis_a222566
