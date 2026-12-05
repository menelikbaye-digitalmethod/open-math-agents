import OMAStatements.S_oeis_a133802

-- Reduction oeis-a133802.R1 of A133802: Even numbers which are not the sum of a pair of cousin primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite verification from the open tail. H1 says that up to 10000 the even positive
numbers that are not a sum of two cousin primes are exactly the 37 listed values; it is a finite
computation. H2 says that every even number above 10000 is such a sum. That is the open part: it
implies infinitely many cousin prime pairs, and it is a binary Goldbach-type problem on top. All 37
listed values are below 2953, so the two parts give the full equality of sets.
-/

namespace OMA.R_oeis_a133802_R1

open OMA.S_oeis_a133802

/-- Finite part: up to 10000 the even positive non-sums are exactly the 37 listed values. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10000 →
    ((0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q) ↔
      n ∈ ({2, 4, 8, 12, 68, 72, 76, 278, 282, 286, 638, 642, 644, 648, 652, 908, 912, 916, 1058,
        1062, 1066, 1328, 1332, 1336, 1418, 1422, 2114, 2118, 2122, 2294, 2298, 2302, 2528, 2532,
        2536, 2948, 2952} : Set ℕ))

/-- Tail: every even number above 10000 is a sum of two cousin primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n → ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133802.main := by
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

end OMA.R_oeis_a133802_R1
