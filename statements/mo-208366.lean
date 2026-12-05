import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

/-! The proposed two identities for the factors need not hold. There
are compatible factors of arbitrarily high polynomial degree and
the inverse Laurent matrix can have terms of arbitrarily negative degree.

Source: https://mathoverflow.net/questions/208366
-/

namespace OMA.S_mo_208366

open Matrix Polynomial LaurentPolynomial
open scoped MatrixGroups

noncomputable def t : (LaurentSeries ℂ)ˣ :=
  Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero)

noncomputable def evalA (u : (LaurentSeries ℂ)ˣ) :
    SL(2, LaurentPolynomial ℂ) →* SL(2, LaurentSeries ℂ) :=
  SpecialLinearGroup.map (LaurentPolynomial.eval₂ HahnSeries.C u)

noncomputable def evalP (u : (LaurentSeries ℂ)ˣ) :
    SL(2, Polynomial ℂ) →* SL(2, LaurentSeries ℂ) :=
  SpecialLinearGroup.map (Polynomial.eval₂RingHom HahnSeries.C u)

def compatible (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)) : Prop :=
  evalA t A = evalP t⁻¹ B * ((evalA (-t) A)⁻¹).transpose * evalP t C

theorem main :
    (∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      evalP t⁻¹ B * ((evalP ((-t)⁻¹) B)⁻¹).transpose ≠ 1 ∧
      ((evalP (-t) C)⁻¹).transpose * evalP t C ≠ 1) ∧
    (∀ n : ℕ,
      (∃ (A : SL(2, LaurentPolynomial ℂ)) (B : SL(2, Polynomial ℂ)),
        compatible A B 1 ∧ (B 0 1).natDegree = n ∧
        ((evalA t A)⁻¹) 0 1 = -((↑(t⁻¹) : LaurentSeries ℂ) ^ n)) ∧
      (∃ (A : SL(2, LaurentPolynomial ℂ)) (C : SL(2, Polynomial ℂ)),
        compatible A 1 C ∧ (C 0 1).natDegree = n)) ∧
    (∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      ∀ k : ℤ, (Matrix.of fun i j => (((evalA t A)⁻¹) i j).coeff k).det = 0) := by sorry

end OMA.S_mo_208366
