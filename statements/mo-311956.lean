import Mathlib

/-!
# Zeros of p-adic power series and rationality

Source: https://mathoverflow.net/questions/311956
Credit: @romechenko

On the closed unit bidisc, use the zero set of y − f(x), where f is a
lacunary Tate series. Its graph on rational points cannot be contained
in the zero set of any nonzero polynomial. This already obstructs equality
of the zero loci in the affinoid spectrum.
-/

namespace OMA.S_mo_311956

noncomputable def lacunary (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  ∑' n : ℕ, (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial

def OnUnitBidisc {p : ℕ} [Fact p.Prime] (z : Fin 2 → ℚ_[p]) : Prop :=
  ∀ i, ‖z i‖ ≤ 1

/-- A rational function that extends to the bidisc satisfies this equation
after multiplication by a nonzero polynomial denominator. -/
def SatisfiesRationalEquation (p : ℕ) [Fact p.Prime]
    (g : (Fin 2 → ℚ_[p]) → ℚ_[p]) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℚ_[p], Q ≠ 0 ∧
    ∀ z : Fin 2 → ℚ_[p], OnUnitBidisc z →
      MvPolynomial.eval z Q * g z = MvPolynomial.eval z P

/-- The rational points of the analytic graph are Zariski dense in the
affine plane, so one cannot realize exactly that zero locus by a rational
element of the Tate algebra. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ x : ℚ_[p], ‖x‖ ≤ 1 →
        Summable (fun n : ℕ => (p : ℚ_[p]) ^ (n + 1) * x ^ (n + 1).factorial) ∧
        ‖lacunary p x‖ ≤ 1) ∧
      (∀ P : MvPolynomial (Fin 2) ℚ_[p], P ≠ 0 →
        ∃ x : ℚ_[p], ‖x‖ ≤ 1 ∧ MvPolynomial.eval ![x, lacunary p x] P ≠ 0) ∧
      ¬ ∃ g : (Fin 2 → ℚ_[p]) → ℚ_[p], SatisfiesRationalEquation p g ∧
        ∀ z : Fin 2 → ℚ_[p], OnUnitBidisc z →
          (g z = 0 ↔ z 1 = lacunary p (z 0)) := by
  sorry

end OMA.S_mo_311956
