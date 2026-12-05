import Mathlib

/-!
# Divisors of smooth numbers in three prescribed intervals

FD_bfa asks for which separated intervals the number of smooth integers
meeting all three has density zero, and whether there can be a logarithmic
saving. The question specifies intervals above the reference divisor and gives
(1, 3, 5) as an example. We use positive integer indices and classify both
bounds for each fixed increasing triple. The cutoff X is real.

Source: https://mathoverflow.net/questions/508991
Credit: @masmt555
-/

namespace OMA.S_mo_508991

open Filter Asymptotics

/-- Some positive divisor of z belongs to the half-open interval with
endpoints v R^j and v R^(j+1). -/
def hits (z v j : ℕ) (R : ℝ) : Prop :=
  ∃ d ∈ z.divisors, (v : ℝ) * R ^ j ≤ (d : ℝ) ∧ (d : ℝ) < (v : ℝ) * R ^ (j + 1)

/-- The count in the question. The same reference divisor is used in all
three intervals, and every prime factor of z is at most Y = R^α. -/
noncomputable def count (α β : ℝ) (j₁ j₂ j₃ : ℕ) (X : ℝ) : ℝ := by
  classical
  let R := X ^ β
  let Y := R ^ α
  exact (((Finset.Icc 1 ⌊X⌋₊).filter fun z =>
    (∀ p : ℕ, p ∈ z.primeFactors → (p : ℝ) ≤ Y) ∧
      ∃ v ∈ z.divisors, hits z v j₁ R ∧ hits z v j₂ R ∧ hits z v j₃ R).card : ℝ)

/-- Classification of the proposed little-o bound and logarithmic saving. -/
theorem main :
    ∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
    ∀ j₁ j₂ j₃ : ℕ, 0 < j₁ → j₁ < j₂ → j₂ < j₃ →
      ((count α β j₁ j₂ j₃ =o[atTop] (fun X : ℝ => X)) ↔ 1 ≤ β * (j₃ : ℝ)) ∧
      ((∃ A : ℝ, 0 < A ∧
        count α β j₁ j₂ j₃ =O[atTop] (fun X : ℝ => X / (Real.log X) ^ A)) ↔
        1 ≤ β * (j₃ : ℝ)) := by
  sorry

end OMA.S_mo_508991
