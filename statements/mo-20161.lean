import Mathlib

/-!
# Splitting fields of shifted generic polynomials in characteristic two

Source: https://mathoverflow.net/questions/20161
Credit: @romechenko

The roots are placed in one algebraic closure of the rational function
field in the generic coefficients. Linear disjointness is expressed by
multiplicativity of the compositum degree. In even degree at least four
there is no restriction on distinct shifts. The quadratic case has the
even-subset-sum obstruction. See Carmon, arXiv:1409.3694, Section 6.
-/

open Polynomial

namespace OMA.S_mo_20161

abbrev CoefficientField (K : Type*) [Field K] (n : ℕ) :=
  FractionRing (MvPolynomial (Fin n) K)

noncomputable def genericPolynomial (K : Type*) [Field K] (n : ℕ) :
    (CoefficientField K n)[X] :=
  X ^ n + ∑ i : Fin n,
    C (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) (MvPolynomial.X i)) *
      X ^ i.val

noncomputable def shiftField (K : Type*) [Field K] (n : ℕ) (ω : K) :
    IntermediateField (CoefficientField K n) (AlgebraicClosure (CoefficientField K n)) :=
  IntermediateField.adjoin (CoefficientField K n)
    (Polynomial.rootSet
      (genericPolynomial K n -
        C (algebraMap (MvPolynomial (Fin n) K) (CoefficientField K n) (MvPolynomial.C ω)))
      (AlgebraicClosure (CoefficientField K n)))

theorem main :
    ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
      (n m : ℕ) (ω : Fin m → K), 2 ≤ n → Even n → Function.Injective ω →
      (Module.finrank (CoefficientField K n)
        (↥(⨆ i : Fin m, shiftField K n (ω i))) = (n.factorial) ^ m ↔
        (n ≠ 2 ∨ ∀ S : Finset (Fin m), S.Nonempty → Even S.card → (∑ i ∈ S, ω i) ≠ 0)) := by
  sorry

end OMA.S_mo_20161
