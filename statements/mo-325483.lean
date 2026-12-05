import Mathlib

/-! # When is a map of topological spaces homotopy equivalent to an algebraic map?
https://mathoverflow.net/questions/325483 -/

noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial

namespace OMA.S_mo_325483

abbrev Aff (A : Type) [CommRing A] := Scheme.Spec.obj (Opposite.op (CommRingCat.of A))
abbrev Points (A : Type) [CommRing A] := A →+* ℂ

/-- The analytic topology on affine complex points: evaluation of each coordinate is continuous. -/
instance (A : Type) [CommRing A] : TopologicalSpace (Points A) :=
  TopologicalSpace.induced (fun p : Points A => (p : A → ℂ)) inferInstance

def evalPoints {A B : Type} [CommRing A] [CommRing B] (f : Aff A ⟶ Aff B) :
    C(Points A, Points B) where
  toFun p := p.comp (Scheme.Spec.preimage f).unop.hom
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun b => (continuous_apply ((Scheme.Spec.preimage f).unop.hom b)).comp
      continuous_induced_dom

def conjugate (A : Type) [CommRing A] : C(Points A, Points A) where
  toFun p := (starRingEnd ℂ).comp p
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun a => Complex.continuous_conj.comp
      ((continuous_apply a).comp continuous_induced_dom)

/-- Induced map on path components. -/
def components {T U : Type} [TopologicalSpace T] [TopologicalSpace U] (g : C(T, U)) :
    ZerothHomotopy T → ZerothHomotopy U :=
  Quotient.lift (fun t => ZerothHomotopy.mk (g t)) fun _ _ h =>
    Quotient.sound (Joined.map h g.continuous)

abbrev R := AdjoinRoot (X ^ 2 + 1 : ℤ[X])

/-- A general obstruction for affine schemes: with the identifications on path
components induced by the chosen weak equivalences, the transported map must
commute with complex conjugation. A homotopy-commutative realization square
induces the required equality on path components. There is a constant map of
complex points failing realization even after arbitrary changes of those
identifications. -/
theorem main :
    (∀ (T U : Type) [TopologicalSpace T] [TopologicalSpace U]
        (g h : C(T, U)), g.Homotopic h → components g = components h) ∧
    (∀ (A B T U : Type) [CommRing A] [CommRing B] [TopologicalSpace T] [TopologicalSpace U]
        (g : C(T, U)) (a : ZerothHomotopy T ≃ ZerothHomotopy (Points A))
        (b : ZerothHomotopy U ≃ ZerothHomotopy (Points B)),
        (∃ f : Aff A ⟶ Aff B, ∀ t, b (components g t) = components (evalPoints f) (a t)) →
        ∀ x, b (components g (a.symm (components (conjugate A) x))) =
          components (conjugate B) (b (components g (a.symm x)))) ∧
    (∃ p : Points R, ¬ ∃ (a b : ZerothHomotopy (Points R) ≃ ZerothHomotopy (Points R))
        (f : Aff R ⟶ Aff R), ∀ t,
          b (components (ContinuousMap.const (Points R) p) t) = components (evalPoints f) (a t)) := by sorry

end OMA.S_mo_325483
