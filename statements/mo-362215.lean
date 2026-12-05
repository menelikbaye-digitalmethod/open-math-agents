import Mathlib

/-!
# Discriminants of the quadratic Gleason polynomials

Source: https://mathoverflow.net/questions/362215
Credit: @romechenko

For z ↦ z² + c, the n-th critical orbit polynomial is the product
of the monic Gleason polynomials over the positive divisors of n.
The question asks about the growth of their log-discriminants and,
in particular, whether the normalized divisor sum is of order log n.
The statement gives exponential lower and upper bounds in the period
and a negative answer to the logarithmic growth question.
-/

open Filter Polynomial

namespace OMA.S_mo_362215

noncomputable def criticalOrbit : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => criticalOrbit n ^ 2 + X

def IsGleasonSequence (G : ℕ → ℤ[X]) : Prop :=
  G 0 = 1 ∧
    ∀ n : ℕ, 0 < n → (G n).Monic ∧
      (∏ d ∈ n.divisors, G d) = criticalOrbit n

noncomputable def logDiscriminant (p : ℤ[X]) : ℝ :=
  Real.log |(p.discr : ℝ)|

noncomputable def averagedLogDiscriminant (G : ℕ → ℤ[X]) (n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors, logDiscriminant (G d)) / (n : ℝ)

theorem main :
    ∃ G : ℕ → ℤ[X], IsGleasonSequence G ∧
      (∀ n : ℕ, 0 < n → (G n).discr ≠ 0) ∧
      (∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
        ∀ n : ℕ, 3 ≤ n →
          lower * (2 : ℝ) ^ n ≤ logDiscriminant (G n) ∧
            logDiscriminant (G n) ≤ upper * (4 : ℝ) ^ n) ∧
      Tendsto (fun n : ℕ => averagedLogDiscriminant G n / Real.log (n : ℝ))
        atTop atTop := by
  sorry

end OMA.S_mo_362215
