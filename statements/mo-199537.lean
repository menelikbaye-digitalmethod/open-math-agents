import Mathlib

/-!
# A free polynomial deformation with a nonreduced fiber

Source: https://mathoverflow.net/questions/199537

The question asks how to trivialize a commutative polynomial deformation of
the symmetric-function ring, using its polynomial generators. A global
trivialization need not exist. This family is free over the parameter ring,
has the countably generated polynomial ring as its fiber at zero, and has
a nonreduced fiber at one.
-/

namespace OMA.S_mo_199537

abbrev Parameter := Polynomial ℤ
abbrev SymmetricFunctionRing := MvPolynomial ℕ ℤ

noncomputable def familyPolynomial : Polynomial (MvPolynomial ℕ Parameter) :=
  Polynomial.X ^ 2 -
    Polynomial.C ((1 - MvPolynomial.C Polynomial.X) * MvPolynomial.X 0)

noncomputable def fiberPolynomial (a : ℤ) : Polynomial SymmetricFunctionRing :=
  familyPolynomial.map (MvPolynomial.map (Polynomial.evalRingHom a))

theorem main :
    Module.Free Parameter (AdjoinRoot familyPolynomial) ∧
    Nonempty (AdjoinRoot (fiberPolynomial 0) ≃+* SymmetricFunctionRing) ∧
    ¬ Nonempty (AdjoinRoot (fiberPolynomial 1) ≃+* SymmetricFunctionRing) := by
  sorry

end OMA.S_mo_199537
