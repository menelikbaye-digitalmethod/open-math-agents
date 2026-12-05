import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Differential operators and commutators

Source: https://mathoverflow.net/questions/251772
Question by Adam Wegert (2016), CC BY-SA 3.0.
Formalization: @momiji555 using Codex (gpt-6.1-sol).

A closed manifold means compact, Hausdorff, second countable, smooth, and
without boundary. The model is all of real Euclidean n-space; no connectedness
or orientability is assumed. Functions and scalar differential operators are
real and smooth, as in the coordinate-function/vector-field formulation.

Vector fields act on smooth functions as real derivations. On finite-dimensional
real smooth manifolds these are precisely the smooth vector fields.
`mulOp a` is multiplication by the function a, and `comm P Q` is P Q - Q P.
Composition in the source expression B_i D means first D, then B_i.

The differential-operator filtration is defined by iterated commutators with
multiplication operators: order at most zero means multiplication, and order
at most q+1 means that every such commutator has order at most q. On smooth
functions this is the usual finite-order differential-operator definition.
`OrderExactly` records exact order; the zero operator has no finite exact
order. An operator of order strictly below zero is zero, so q=0 is included
with a zero remainder. The same finite families work for every q and D.
-/

namespace OMA.S_mo_251772

open scoped Manifold ContDiff

/-- Smooth real functions on a real n-dimensional manifold. -/
abbrev Functions (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :=
  C^∞⟮modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)), M; ℝ⟯

/-- A function is identified with its multiplication operator. -/
noncomputable def mulOp {A : Type*} [CommRing A] [Algebra ℝ A]
    (a : A) : Module.End ℝ A := LinearMap.mulLeft ℝ a

/-- Operator commutator, in the order used in the question. -/
def comm {A : Type*} [AddCommGroup A] [Module ℝ A]
    (P Q : Module.End ℝ A) : Module.End ℝ A :=
  P.comp Q - Q.comp P

/-- The usual commutator filtration of scalar differential operators. -/
def OrderLE {A : Type*} [CommRing A] [Algebra ℝ A] :
    ℕ → Module.End ℝ A → Prop
  | 0, D => ∃ a : A, D = mulOp a
  | q + 1, D => ∀ a : A, OrderLE q (comm D (mulOp a))

/-- Exact order; the zero operator is not assigned a finite exact order. -/
def OrderExactly {A : Type*} [CommRing A] [Algebra ℝ A] :
    ℕ → Module.End ℝ A → Prop
  | 0, D => OrderLE 0 D ∧ D ≠ 0
  | q + 1, D => OrderLE (q + 1) D ∧ ¬ OrderLE q D

/-- Strict order bound, including the negative-order convention at q=0. -/
def OrderLT {A : Type*} [CommRing A] [Algebra ℝ A] :
    ℕ → Module.End ℝ A → Prop
  | 0, R => R = 0
  | q + 1, R => OrderLE q R

theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ M]
      [CompactSpace M],
      ∃ (N : ℕ) (a : Fin N → Functions n M)
        (b : Fin N → Derivation ℝ (Functions n M) (Functions n M)),
        (∑ i : Fin N, comm (b i).toLinearMap (mulOp (a i))) =
          n • (LinearMap.id : Module.End ℝ (Functions n M)) ∧
        ∀ (q : ℕ) (D : Module.End ℝ (Functions n M)),
          OrderExactly q D →
          ∃ R : Module.End ℝ (Functions n M), OrderLT q R ∧
            (n + q) • D =
              (∑ i : Fin N, comm ((b i).toLinearMap.comp D) (mulOp (a i))) + R := by
  sorry

end OMA.S_mo_251772
