import Mathlib

/-!
# Bounded-degree closed points on affine varieties

Source: https://mathoverflow.net/questions/128388
Credit: @romechenko

A nonempty zero locus in n variables cut out by polynomials of degree
at most D has a point in an extension of degree at most D^n over an
infinite base field. For a finite field with q elements, one may first
pass to an extension of degree s with q^s > D^n. Linear sections and
the affine Bézout bound then give the stated degree over the base.
-/

namespace OMA.S_mo_128388

def HasGeometricPoint {K : Type*} [Field K] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) : Prop :=
  ∃ x : Fin n → AlgebraicClosure K,
    ∀ i, MvPolynomial.eval₂ (algebraMap K (AlgebraicClosure K)) x (f i) = 0

def HasPointOfDegreeAtMost {K : Type*} [Field K] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) (B : ℕ) : Prop :=
  ∃ L : IntermediateField K (AlgebraicClosure K),
    FiniteDimensional K ↥L ∧ Module.finrank K ↥L ≤ B ∧
      ∃ x : Fin n → L, ∀ i, MvPolynomial.eval₂ (algebraMap K L) x (f i) = 0

theorem main :
    ∀ (K : Type*) [Field K] (n m D : ℕ) (f : Fin m → MvPolynomial (Fin n) K),
      0 < D → (∀ i, (f i).totalDegree ≤ D) → HasGeometricPoint f →
      (Infinite K → HasPointOfDegreeAtMost f (D ^ n)) ∧
      (∀ [Fintype K], ∀ s : ℕ, 0 < s → D ^ n < Fintype.card K ^ s →
        HasPointOfDegreeAtMost f (s * D ^ n)) := by
  sorry

end OMA.S_mo_128388
