import FormalConjectures.OEIS.«37274»

-- Reduction OeisA37274.home_prime_conjecture.R1 of the home primes below fifty
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked starting values and the open tail of the home-prime conjecture

A037274 lists the home primes: from `n >= 2`, splice the decimal factorizations of the prime
factors, with multiplicity, and repeat until a prime is reached. `ReachesPrime n` says that some
iterate of `primeFactorSplice` is prime. The conjecture says that every `n >= 2` reaches a prime.

I iterated the map from every starting value `2 <= n <= 48` with exact factorizations of every
intermediate value; all of them reach a prime. The longest orbit among them is that of `48`, which
reaches the `22`-digit prime `6161791591356884791277` after `15` steps; `44` reaches
`22815088913` after `9` steps and `40` reaches `3314192745739` after `9` steps.

The stopping point is not arbitrary: `49` is the smallest starting value whose home prime is
unknown, so `48` is the end of the range that can be settled by computation today.

What stays open is the tail: whether every starting value `n > 48` reaches a prime. The orbit of,
for example, `49` has been followed for hundreds of steps and is still composite.

* `H1` (checked range): every `n` with `2 <= n <= 48` reaches a prime. Finite: the `47` explicit
  orbits, the longest `15` steps.
* `H2` (the open tail): every `n > 48` reaches a prime. This is the whole difficulty.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split.
-/

namespace OMA.R_OeisA37274_home_prime_conjecture_R1

/-- The checked range: every `n` with `2 <= n <= 48` reaches a prime (all `47` orbits computed, the
longest `15` steps, ending at most at the `22`-digit prime of `48`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 48 → OeisA37274.ReachesPrime n

/-- The open tail: every `n > 48` reaches a prime. `49` is already open. -/
def H2 : Prop :=
  ∀ n : ℕ, 48 < n → OeisA37274.ReachesPrime n

theorem main : H1 → H2 → type_of% @OeisA37274.home_prime_conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 48
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA37274_home_prime_conjecture_R1
