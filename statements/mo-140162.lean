import Mathlib

/-!
# A refinement of Lehmer's conjecture

Source: https://mathoverflow.net/questions/140162/a-refinement-of-lehmers-conjecture
Credit: @romechenko

This is Vesselin Dimitrov's inequality under “Original post,” labelled
“Problem.” The comparison of the infimum with the maximum is expressed by
requiring the inequality for every eligible element and every eligible set
of primes.
-/

namespace OMA.S_mo_140162

universe u v

open NumberField

/-- The prime ideals of the ring of integers of `K` above the rational prime `p`. -/
def primesAbove (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    Set (Ideal (RingOfIntegers K)) :=
  (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (RingOfIntegers K)

/-- The proportion used in the bound: the number of degree-one primes above
`p` divided by the degree of `K` over the rationals. -/
noncomputable def splittingProportion (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  (({P ∈ primesAbove K p | P.inertiaDeg ℤ = 1} : Set (Ideal (RingOfIntegers K))).ncard : ℝ) /
    (Module.finrank ℚ K : ℝ)

/-- Mathlib's logarithmic height divided by the degree of the ambient
number field gives the absolute logarithmic height. -/
noncomputable def absoluteLogHeight {L : Type*} [Field L] [NumberField L] (α : L) : ℝ :=
  Height.logHeight₁ α / (Module.finrank ℚ L : ℝ)

theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : Type u) (L : Type v) [Field K] [Field L] [NumberField K] [NumberField L]
        [Algebra K L] (S : Finset ℕ) (hS : S.Nonempty),
        Module.finrank K L ≤ S.card →
        (∀ p ∈ S, p.Prime ∧ ∀ P ∈ primesAbove K p, P.ramificationIdx ℤ = 1) →
        ∀ α : L, α ≠ 0 → (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
          c * S.inf' hS (fun p => splittingProportion K p * (Real.log p / p)) ≤
            absoluteLogHeight α := by
  sorry

end OMA.S_mo_140162
