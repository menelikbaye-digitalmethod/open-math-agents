import OMAStatements.S_oeis_a251360

-- Reduction oeis-a251360.R1 of A251360: Numbers k such that k is the concatenation of prime factors of pi(k), in increasing order.
-- Credit: @Wrosoly
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a251360_R1

open OMA.S_oeis_a251360

/-- A hit of the concatenation with multiplicity cannot come from a nonsquarefree value of `pi(k)`. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k →
  k = withMult (Nat.primeCounting k) → Squarefree (Nat.primeCounting k)

/-- A hit of the distinct-prime concatenation cannot come from a nonsquarefree value of `pi(k)`. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k →
  k = distinctCat (Nat.primeCounting k) → Squarefree (Nat.primeCounting k)

theorem withMult_eq_distinctCat_of_squarefree {n : ℕ} (hn : Squarefree n) :
    withMult n = distinctCat n := by
  unfold withMult distinctCat
  have hsorted : n.primeFactors.sort (· ≤ ·) = n.primeFactorsList := by
    change n.primeFactorsList.toFinset.sort (· ≤ ·) = n.primeFactorsList
    exact (List.toFinset_sort (· ≤ ·) hn.nodup_primeFactorsList).2
      (Nat.primeFactorsList_sorted n).pairwise
  rw [hsorted]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251360.main := by
  intro hwith hdistinct k hk
  by_cases hsq : Squarefree (Nat.primeCounting k)
  · rw [withMult_eq_distinctCat_of_squarefree hsq]
  · constructor
    · intro h
      exact False.elim (hsq (hwith k hk h))
    · intro h
      exact False.elim (hsq (hdistinct k hk h))

end OMA.R_oeis_a251360_R1
