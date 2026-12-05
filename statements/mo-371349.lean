import Mathlib

/-! # Closed map of schemes and Frobenius reciprocity
Source: https://mathoverflow.net/questions/371349

On quasi-coherent modules the affine projection formula holds for every ring
map, even the nonclosed morphism Spec ℚ → Spec ℤ. Thus it cannot characterize
closed scheme morphisms. A topological replacement uses the fiberwise right
adjoint: closedness is precisely preservation of opens by this adjoint,
which satisfies the union reciprocity law. In particular closed morphisms
satisfy that law for the right adjoint on opens as well.
-/

open AlgebraicGeometry
namespace OMA.S_mo_371349

def openPush {X Y : Scheme} (f : X ⟶ Y) (U : Set X) : Set Y :=
  interior {y | ∀ x, f x = y → x ∈ U}

def setPush {X Y : Scheme} (f : X ⟶ Y) (U : Set X) : Set Y :=
  {y | ∀ x, f x = y → x ∈ U}

/-- The affine quasi-coherent projection formula, specifying its canonical map.
The two sides are written in the opposite order using the inverse isomorphism. -/
def AffineProjectionFormula (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ (M N : Type) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N],
    ∃ e : TensorProduct S M (TensorProduct R S N) ≃ₗ[S] TensorProduct R M N,
      ∀ (m : M) (s : S) (n : N),
        e (TensorProduct.tmul S m (TensorProduct.tmul R s n)) =
          TensorProduct.tmul R (s • m) n

theorem main :
    (∀ (X Y : Scheme) (f : X ⟶ Y),
      (IsClosedMap f → ∀ (V : Set Y) (U : Set X), IsOpen V → IsOpen U →
        openPush f (f ⁻¹' V ∪ U) = V ∪ openPush f U) ∧
      (IsClosedMap f ↔
        (∀ U : Set X, IsOpen U → IsOpen (setPush f U)) ∧
        (∀ (V : Set Y) (U : Set X),
          setPush f (f ⁻¹' V ∪ U) = V ∪ setPush f U))) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S],
      AffineProjectionFormula R S) ∧
    (AffineProjectionFormula ℤ ℚ ∧
      ¬ IsClosedMap (PrimeSpectrum.comap (algebraMap ℤ ℚ))) := by sorry

end OMA.S_mo_371349
