import Mathlib

/-!
Antony, Barman and Miska ask when the quotient set of the nonzero integer
values of an integral form is dense in the p-adic numbers.
Source: https://arxiv.org/abs/2201.04372, Introduction.

The criterion uses a finite set of nonzero rational targets and a fixed
relative p-adic precision, both depending only on the prime and the degree.
For each target a single pair of integer vectors must pass the indicated
inequality. After clearing denominators this is a valuation comparison
between integers. The same targets work for every number of variables.
-/

namespace OMA.S_arxiv_2201_04372

open MvPolynomial

def ratios (p : ℕ) [Fact p.Prime] {m : ℕ} (F : MvPolynomial (Fin m) ℤ) : Set ℚ_[p] :=
  {z | ∃ x y : Fin m → ℤ, eval x F ≠ 0 ∧ eval y F ≠ 0 ∧
    z = (eval x F : ℚ_[p]) / (eval y F : ℚ_[p])}

theorem main : ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 0 < d →
    ∃ (S : Finset ℚ) (k : ℕ), 0 ∉ S ∧ ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℤ),
      F.IsHomogeneous d → (Dense (ratios p F) ↔
        ∀ c ∈ S, ∃ x y : Fin m → ℤ, eval x F ≠ 0 ∧ eval y F ≠ 0 ∧
          ‖(eval x F : ℚ_[p]) - (c : ℚ_[p]) * (eval y F : ℚ_[p])‖ <
            (p : ℝ) ^ (-(k : ℤ)) * ‖(c : ℚ_[p]) * (eval y F : ℚ_[p])‖) := by
  sorry

end OMA.S_arxiv_2201_04372
