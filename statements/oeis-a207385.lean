import Mathlib

/-!
# Two rank-step sequences from prime counting and the logarithm

Source: https://oeis.org/A207385
Credit: @harryxo

The conjecture is that both rank-step sequences for the joint ranking of
j + pi(j) and k + (k + 1) / log(k + 1) have all terms in {1, 2, 3}.

Formalization notes:
* The comment refers to A207835 where the logarithmic rank-step sequence in
  the title is A207385. The two ranked sequences are fixed by the displayed
  formulas, the example, and the definitions of A207384 and A207385.
* Both inputs start at 1. The prime counting function includes primes at its
  endpoint. The logarithm is natural.
* The rank step is the cardinality of the distinct values in the joint
  ranking in the half-open interval between the two consecutive values,
  excluding the lower endpoint. Ranking uses a union, so ties count once.
  Extended cardinality also excludes an infinite interval from the stated range.
-/

namespace OMA.S_oeis_a207385

def primeTerms (n : ℕ) : ℝ := ((n + Nat.primeCounting n : ℕ) : ℝ)

noncomputable def logTerms (n : ℕ) : ℝ :=
  (n : ℝ) + ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)

def termSet (f : ℕ → ℝ) : Set ℝ := f '' Set.Ici 1

def ranked (f g : ℕ → ℝ) : Set ℝ := termSet f ∪ termSet g

noncomputable def rankStep (f g : ℕ → ℝ) (n : ℕ) : ℕ∞ :=
  (Set.Ioc (f n) (f (n + 1)) ∩ ranked f g).encard

theorem main : ∀ n : ℕ, 1 ≤ n →
    rankStep primeTerms logTerms n ∈ ({1, 2, 3} : Set ℕ∞) ∧
    rankStep logTerms primeTerms n ∈ ({1, 2, 3} : Set ℕ∞) := by
  sorry

end OMA.S_oeis_a207385
