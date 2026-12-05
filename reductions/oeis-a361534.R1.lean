import OMAStatements.S_oeis_a361534

-- Reduction oeis-a361534.R1 of A361534: Let h,i,j be the latest 3 terms in the sequence, starting with a(1)=1, a(2)=2, a(3)=3. Let R = rad(h*i*j), where rad is A007947, a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a361534: existence of the sequence, and the permutation core

The target asks for a sequence starting `1, 2, 3` that follows the rule (the chosen prime of the last three terms,
then the least unused positive multiple of it), is a permutation of the positive integers, and lists the primes in
increasing order. This splits it into its two independent halves.

* `H1` (existence, provable): some sequence starts `1, 2, 3` and follows the rule at every step. The chosen prime
  exists as soon as one of the last three terms exceeds `1`: among the prime factors of their product take the least
  divisibility count, then the largest prime. The least unused multiple exists because only finitely many values are
  used. Every term after the first is at least `2`, so the construction never stops.
* `H2` (the open core): every sequence following the rule is a permutation of the positive integers with the primes in
  natural order. This is the conjecture of the entry.

`main` combines them.
-/

namespace OMA.R_oeis_a361534_R1

open OMA.S_oeis_a361534

/-- Some sequence starts `1, 2, 3` and follows the rule at every step. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
    ∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))

/-- Every sequence following the rule is a permutation with the primes in natural order. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) →
    Set.BijOn a Set.univ (Set.Ioi 0) ∧ ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361534.main := by
  rintro ⟨a, h0, h1, h2, hrec⟩ hH2
  exact ⟨a, h0, h1, h2, hrec, hH2 a h0 h1 h2 hrec⟩

end OMA.R_oeis_a361534_R1
