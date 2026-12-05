import OMAStatements.S_oeis_a242345

-- Reduction oeis-a242345.R1 of A242345: Number of primes p < prime(n) with p and 2^p - p both primitive roots modulo prime(n).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split Sun's conjecture into a finite range and the tail.

* `H1` (provable): every prime `3 ≤ p ≤ 2000` has a witness `q`. The least witnesses are at most
  `307` for all `p ≤ 5000`. A finite check with explicit witnesses settles it: `q` and
  `2 ^ q - q` have order `p - 1` modulo `p` once their `(p - 1)`-th powers are `1` and no proper
  divisor `d` of `p - 1` gives `1`.
* `H2` (open): every prime `p > 2000` has a witness. This needs primes `q < p` that are primitive
  roots with `2 ^ q - q` also a primitive root. Even "the least prime primitive root is below
  `p`" is known only through character-sum (Burgess) or GRH-type bounds.
-/

namespace OMA.R_oeis_a242345_R1

open OMA.S_oeis_a242345

/-- Sun's conjecture for the primes `3 ≤ p ≤ 2000`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ 2000 →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod (2 ^ q - q) p

/-- Sun's conjecture for the primes `p > 2000`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2000 < p →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod (2 ^ q - q) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242345.main := by
  intro h1 h2 p hp hp2
  by_cases h : p ≤ 2000
  · exact h1 p hp hp2 h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a242345_R1
