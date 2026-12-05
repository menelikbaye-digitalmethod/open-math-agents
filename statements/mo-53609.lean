import Mathlib

open scoped BigOperators

namespace OMA.S_mo_53609

abbrev RationalCode := ℤ × ℕ
abbrev RealAlgebraicCode := List ℤ × RationalCode × RationalCode
abbrev PolynomialCode := List (List ℕ × RealAlgebraicCode)
abbrev SystemCode := ℕ × List PolynomialCode

noncomputable def rationalValue (r : RationalCode) : ℝ := (r.1 : ℝ) / (r.2 : ℝ)

def IsRootInInterval (a : RealAlgebraicCode) (x : ℝ) : Prop :=
  rationalValue a.2.1 < x ∧ x < rationalValue a.2.2 ∧
    a.1.foldr (fun c y => (c : ℝ) + x * y) 0 = 0

def ValidCoefficient (a : RealAlgebraicCode) : Prop :=
  0 < a.2.1.2 ∧ 0 < a.2.2.2 ∧ ∃! x, IsRootInInterval a x

def ValidSystem (input : SystemCode) : Prop :=
  ∀ polynomial ∈ input.2, ∀ term ∈ polynomial,
    term.1.length = input.1 ∧ ValidCoefficient term.2

noncomputable def coefficientValue (a : RealAlgebraicCode) : ℝ := by
  classical
  exact if h : ∃ x, IsRootInInterval a x then Classical.choose h else 0

noncomputable def evaluate {n : ℕ} (polynomial : PolynomialCode) (x : Fin n → ℝ) : ℝ :=
  (polynomial.map fun term =>
    coefficientValue term.2 * ∏ i : Fin n, x i ^ (term.1[i.val]?.getD 0)).sum

def SeparatedFromLattice (input : SystemCode) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ x : Fin input.1 → ℝ, (∀ polynomial ∈ input.2, evaluate polynomial x = 0) →
      ∀ z : Fin input.1 → ℤ, ε ^ 2 ≤ ∑ i, (x i - (z i : ℝ)) ^ 2

/-- Decidability of a positive distance from an algebraic zero set to the integer lattice. -/
theorem main :
    ∃ algorithm : SystemCode → Bool, Computable algorithm ∧
      ∀ input : SystemCode, ValidSystem input →
        (algorithm input = true ↔ SeparatedFromLattice input) := by
  sorry

end OMA.S_mo_53609
