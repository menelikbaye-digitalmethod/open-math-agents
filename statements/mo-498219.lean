import Mathlib

/-!
# When h-vector symmetry implies Gorenstein

Source: https://mathoverflow.net/questions/498219
Credit: @romechenko

A sufficient condition is that the quotient has an Artinian reduction by a
homogeneous regular sequence and the reduction is level. The regular sequence
may have positive degrees other than one. The Gorenstein conclusion is the
type-one criterion: the socle of that Artinian reduction has dimension one.
-/

namespace OMA.S_mo_498219

abbrev PolynomialRing (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

def IsHomogeneousIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (PolynomialRing K n)) : Prop :=
  ∀ f ∈ I, ∀ q : ℕ, MvPolynomial.homogeneousComponent q f ∈ I

noncomputable def gradedPiece {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (PolynomialRing K n)) (q : ℕ) : Submodule K (PolynomialRing K n ⧸ I) :=
  (MvPolynomial.homogeneousSubmodule (Fin n) K q).map (Ideal.Quotient.mkₐ K I).toLinearMap

noncomputable def prefixIdeal {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (PolynomialRing K n)) (f : Fin d → PolynomialRing K n)
    (j : ℕ) : Ideal (PolynomialRing K n) :=
  I ⊔ Ideal.span {a | ∃ i : Fin d, i.val < j ∧ a = f i}

/-- Each parameter is homogeneous of positive degree and regular modulo the
previous ones. The final quotient has only finitely many nonzero degrees. -/
def IsRegularReduction {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (PolynomialRing K n)) (f : Fin d → PolynomialRing K n) : Prop :=
  (∀ i, ∃ q : ℕ, 0 < q ∧ (f i).IsHomogeneous q) ∧
  (∀ i (a : PolynomialRing K n), f i * a ∈ prefixIdeal I f i.val → a ∈ prefixIdeal I f i.val) ∧
  ∃ q : ℕ, ∀ j : ℕ, q < j → gradedPiece (prefixIdeal I f d) j = ⊥

/-- The socle is the common annihilator of the images of the variables. -/
noncomputable def socle {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (PolynomialRing K n)) : Submodule K (PolynomialRing K n ⧸ I) where
  carrier := {a | ∀ i : Fin n, Ideal.Quotient.mk I (MvPolynomial.X i) * a = 0}
  zero_mem' := by
    intro i
    exact mul_zero _
  add_mem' := by
    intro a b ha hb i
    change (∀ i : Fin n, Ideal.Quotient.mk I (MvPolynomial.X i) * a = 0) at ha
    change (∀ i : Fin n, Ideal.Quotient.mk I (MvPolynomial.X i) * b = 0) at hb
    change Ideal.Quotient.mk I (MvPolynomial.X i) * (a + b) = 0
    simp [mul_add, ha i, hb i]
  smul_mem' := by
    intro c a ha i
    change (∀ i : Fin n, Ideal.Quotient.mk I (MvPolynomial.X i) * a = 0) at ha
    change Ideal.Quotient.mk I (MvPolynomial.X i) * (c • a) = 0
    exact (Algebra.mul_smul_comm c (Ideal.Quotient.mk I (MvPolynomial.X i)) a).trans
      (by rw [ha i, smul_zero])

/-- Extract the coefficients of (1−T)^d times the Hilbert series. -/
def IsHilbertNumerator {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (PolynomialRing K n)) (d : ℕ) (h : Polynomial ℤ) : Prop :=
  ∀ q : ℕ, h.coeff q =
    ∑ j ∈ Finset.Icc 0 (min d q),
      (-1 : ℤ) ^ j * (d.choose j : ℤ) * (Module.finrank K (gradedPiece I (q - j)) : ℤ)

def IsSymmetric (h : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≤ h.natDegree → h.coeff j = h.coeff (h.natDegree - j)

/-- For a level Artinian reduction, a symmetric h-vector forces type one. -/
theorem main :
    ∀ (K : Type*) [Field K] (n d : ℕ)
      (I : Ideal (PolynomialRing K n)) (h : Polynomial ℤ)
      (f : Fin d → PolynomialRing K n),
      I ≠ ⊤ → IsHomogeneousIdeal I → IsRegularReduction I f →
      IsHilbertNumerator I d h → IsSymmetric h →
      (∃ s : ℕ, gradedPiece (prefixIdeal I f d) s ≠ ⊥ ∧
        (∀ j : ℕ, s < j → gradedPiece (prefixIdeal I f d) j = ⊥) ∧
        socle (prefixIdeal I f d) = gradedPiece (prefixIdeal I f d) s) →
      Module.finrank K (socle (prefixIdeal I f d)) = 1 := by
  sorry

end OMA.S_mo_498219
