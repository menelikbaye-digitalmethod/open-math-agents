import Mathlib

/-!
# Composite of two fields contain a given quadratic extension, but each individual doesn't

Source: https://mathoverflow.net/questions/395670
Credit: @pankajarm

What is stated: over the p-adic field F = Q_3 (so p is odd, as the asker allows) there are a
quadratic extension E of F and two finite extensions E₁, E₂ of F, all taken inside a fixed
algebraic closure of F, such that E₁ and E₂ are each disjoint from E (E₁ ∩ E = F and
E₂ ∩ E = F), the composite E₁E₂ contains E, and neither E₁ nor E₂ is a quadratic extension
of F. So the answer to the question, is there any example beyond the biquadratic one, is yes.
Reading choices: the fields are intermediate fields of AlgebraicClosure ℚ_[3]; the composite is
the supremum E₁ ⊔ E₂ there (the asker writes it as a tensor product, which is a loose notation
for the compositum). Disjoint from E is read as intersection equal to the base field ⊥; since E
is quadratic, hence Galois, over F this is the same as linear disjointness and the same as E not
being contained in E_i. Beyond the biquadratic example (where E₁, E₂, E are the three quadratic
subfields of a biquadratic extension) is made precise in the strong form that neither E₁ nor E₂
has degree 2 over F.
Asks left out: the classification of all such triples (E, E₁, E₂) is not attempted; only the
yes/no question whether an example beyond the biquadratic one exists is answered.
How it is settled: proved in the proof file with E = F(β), E₁ = F(α), E₂ = F(α(β-1)/2), where
α^3 = 3 and β^2 = -3; the polynomials X^3 - 3 and X^2 + 3 are irreducible over Q_3 by a
valuation argument, so the degrees are 2, 3, 3, and β = 2γ/α + 1 lies in the composite.
-/

namespace OMA.S_mo_395670

theorem main : ∃ E E₁ E₂ : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]),
    Module.finrank ℚ_[3] E = 2 ∧
    FiniteDimensional ℚ_[3] E₁ ∧ FiniteDimensional ℚ_[3] E₂ ∧
    E₁ ⊓ E = ⊥ ∧ E₂ ⊓ E = ⊥ ∧ E ≤ E₁ ⊔ E₂ ∧
    Module.finrank ℚ_[3] E₁ ≠ 2 ∧ Module.finrank ℚ_[3] E₂ ≠ 2 := by sorry

end OMA.S_mo_395670
