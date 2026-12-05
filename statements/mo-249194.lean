import Mathlib

/-!
# An irrational number equal to its own irrationality measure

Source: https://mathoverflow.net/questions/249194
Credit: @artnoage

The irrationality measure of an irrational real number `θ` is the greatest lower bound
of the exponents `m` for which there exists `C > 0` such that `|θ - p / q| ≥ C / q ^ m`
for all integers `p` and positive integers `q`. The question asks whether there exists an
irrational real number whose irrationality measure equals itself.
-/

namespace OMA.S_mo_249194

/-- Exponents `m` admitting a uniform Diophantine lower bound `|θ - p / q| ≥ C / q ^ m`. -/
def AdmissibleExponents (θ : ℝ) : Set ℝ :=
  {m : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
    C / (q : ℝ) ^ m ≤ |θ - (p : ℝ) / q|}

theorem main :
    ∃ θ : ℝ, Irrational θ ∧ IsGLB (AdmissibleExponents θ) θ := by
  sorry

end OMA.S_mo_249194
