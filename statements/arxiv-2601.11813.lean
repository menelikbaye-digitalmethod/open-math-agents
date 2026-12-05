import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2601_11813

abbrev Coordinates := Fin 5 → ℂ
abbrev Parameter := Fin 2 → ℂ
abbrev QuinticMonomial := {e : Fin 5 → Fin 6 // ∑ i, (e i).val = 5}
abbrev QuinticCoefficients := QuinticMonomial → ℂ
abbrev BinaryForms (d : ℕ) := Fin 5 → Fin (d + 1) → ℂ

noncomputable def quinticForm (coeff : QuinticCoefficients) : MvPolynomial (Fin 5) ℂ := by
  classical
  exact ∑ e : QuinticMonomial,
    MvPolynomial.C (coeff e) * ∏ i : Fin 5, MvPolynomial.X i ^ (e.val i).val

def ProperProjectiveClosed (S : Set QuinticCoefficients) : Prop :=
  (∃ a : QuinticCoefficients, a ≠ 0 ∧ a ∉ S) ∧
    ∃ equations : Set (MvPolynomial QuinticMonomial ℂ),
      (∀ p ∈ equations, ∃ d : ℕ, p.IsHomogeneous d) ∧
        ∀ a : QuinticCoefficients, a ∈ S ↔ ∀ p ∈ equations, MvPolynomial.eval a p = 0

def SmoothQuintic (F : MvPolynomial (Fin 5) ℂ) : Prop :=
  ∀ x : Coordinates, x ≠ 0 → MvPolynomial.eval x F = 0 →
    ∃ i : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv i F) ≠ 0

noncomputable def evaluateForms {d : ℕ} (forms : BinaryForms d) (x : Parameter) :
    Coordinates :=
  fun i => ∑ j : Fin (d + 1), forms i j * (x 0) ^ j.val * (x 1) ^ (d - j.val)

def affineParameter (s : ℂ) : Parameter := fun i => if i = 0 then 1 else s

def SameProjectivePoint (x y : Coordinates) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ y = a • x

def RationalParameterization (F : MvPolynomial (Fin 5) ℂ) {d : ℕ}
    (forms : BinaryForms d) : Prop :=
  (∀ x : Parameter, x ≠ 0 →
    evaluateForms forms x ≠ 0 ∧ MvPolynomial.eval (evaluateForms forms x) F = 0) ∧
    ∃ exceptional : Finset ℂ, ∀ s t : ℂ, s ∉ exceptional → t ∉ exceptional →
      SameProjectivePoint (evaluateForms forms (affineParameter s))
        (evaluateForms forms (affineParameter t)) → s = t

def curveRepresentatives {d : ℕ} (forms : BinaryForms d) : Set Coordinates :=
  {y | ∃ x : Parameter, x ≠ 0 ∧ SameProjectivePoint (evaluateForms forms x) y}

def RationalCurves (d : ℕ) (F : MvPolynomial (Fin 5) ℂ) : Set (Set Coordinates) :=
  {C | ∃ forms : BinaryForms d, RationalParameterization F forms ∧
    C = curveRepresentatives forms}

/-- The finiteness assertion of Clemens's conjecture for rational curves on quintic threefolds. -/
theorem main :
    ∃ exceptional : ℕ → Set QuinticCoefficients,
      (∀ i, ProperProjectiveClosed (exceptional i)) ∧
        ∀ a : QuinticCoefficients, a ≠ 0 → (∀ i, a ∉ exceptional i) →
          SmoothQuintic (quinticForm a) ∧
            ∀ d : ℕ, 1 ≤ d → (RationalCurves d (quinticForm a)).Finite := by
  sorry

end OMA.S_arxiv_2601_11813
