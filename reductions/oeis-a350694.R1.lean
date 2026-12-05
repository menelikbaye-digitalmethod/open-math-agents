import OMAStatements.S_oeis_a350694

-- Reduction oeis-a350694.R1 of A350694: Numbers that can be written as p*q+r where p,q,r are primes (not necessarily distinct) such that p+q+r is prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite verification from the open tail. H1 says that up to 10000 the even positive
numbers that are not terms are exactly the eight listed values; it is a finite computation. H2 says
that every even number above 10000 is a term. That is the open part: a Goldbach-type ternary problem
with the extra condition that p + q + r is prime. All eight listed values are below 61, so the two
parts give the full equality of sets.
-/

namespace OMA.R_oeis_a350694_R1

open OMA.S_oeis_a350694

/-- Finite part: up to 10000 the even positive non-terms are exactly the eight listed values. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10000 →
    ((0 < n ∧ Even n ∧ ¬ IsTerm n) ↔ n ∈ ({2, 4, 6, 10, 12, 30, 48, 60} : Set ℕ))

/-- Tail: every even number above 10000 is a term. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n → IsTerm n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350694.main := by
  intro h1 h2
  ext n
  rw [Set.mem_setOf_eq]
  by_cases hn : n ≤ 10000
  · exact h1 n hn
  · constructor
    · rintro ⟨-, he, hnt⟩
      exact (hnt (h2 n (by omega) he)).elim
    · intro h
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega

end OMA.R_oeis_a350694_R1
