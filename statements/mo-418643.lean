import Mathlib

/-!
# Derived functors of inverse limit in abelian categories?

Source: https://mathoverflow.net/questions/418643
Asked by FDR.
Credit: @evnsnclr
-/

namespace OMA.S_mo_418643

open CategoryTheory CategoryTheory.Limits

universe u v w s

variable {A : Type*} {B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- Exactness at the common object of two successive maps. -/
def ExactPair {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).Exact

/-- A cohomological delta functor on an abelian category, indexed from degree zero. -/
structure CohomologicalDeltaFunctor (A : Type*) (B : Type*)
    [Category* A] [Category* B] [Abelian A] [Abelian B] where
  T : ℕ → (A ⥤ B)
  additive (n : ℕ) : (T n).Additive
  δ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    (T n).obj S.X₃ ⟶ (T (n + 1)).obj S.X₁
  naturality (n : ℕ) {S S' : ShortComplex A} (f : S ⟶ S')
      (hS : S.ShortExact) (hS' : S'.ShortExact) :
    (T n).map f.τ₃ ≫ δ n S' hS' = δ n S hS ≫ (T (n + 1)).map f.τ₁
  mono_zero (S : ShortComplex A) (hS : S.ShortExact) : Mono ((T 0).map S.f)
  exact_middle (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    ExactPair ((T n).map S.f) ((T n).map S.g)
  exact_before_δ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    ExactPair ((T n).map S.g) (δ n S hS)
  exact_after_δ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    ExactPair (δ n S hS) ((T (n + 1)).map S.f)

/-- A map out of degree zero extends uniquely to a map of delta functors. -/
def CohomologicalDeltaFunctor.IsUniversal (D : CohomologicalDeltaFunctor A B) : Prop :=
  ∀ (E : CohomologicalDeltaFunctor A B) (φ : D.T 0 ⟶ E.T 0),
    ∃! τ : ∀ n, D.T n ⟶ E.T n,
      τ 0 = φ ∧
        ∀ (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact),
          (τ n).app S.X₃ ≫ E.δ n S hS = D.δ n S hS ≫ (τ (n + 1)).app S.X₁

/-- The inverse limit uses the opposite of the category associated to the poset. -/
noncomputable def inverseLimit (I : Type u) [PartialOrder I] [Finite I]
    (C : Type v) [Category.{w} C] [Abelian C] : (Iᵒᵖ ⥤ C) ⥤ C :=
  letI := Fintype.ofFinite I
  lim

/--
Part (1) asks whether the right derived functors of inverse limit exist for every
finite poset and every abelian category with direct sums.
FDR asks this at https://mathoverflow.net/questions/418643.

The opening sentence gives a finite partial order, viewed as a category with one
arrow from i to j when i ≤ j, and uses diagrams on its opposite. Finiteness includes
the empty poset. The next sentence gives direct sums, interpreted as all small
coproducts in the indexing universe s. The phrase derived functors in part (1)
is read as a universal cohomological delta functor in
all nonnegative degrees whose degree zero is naturally isomorphic to inverse limit.
The universal property follows the convention at
https://stacks.math.columbia.edu/tag/010S.

Controls. Over the field with two elements, enumerated all scalar maps in
one-dimensional diagrams on a singleton, an arrow, and a cospan. The kernel
of the degree-zero cochain differential agreed with the independently enumerated
compatible tuples. The cospan with two zero maps had one-dimensional degree-one
cohomology. In all seven cases the map into the coinduced replacement was
injective and the replacement had zero degree-one cohomology.

Not stated here: Part (2), which asks for computation by the Roos complex, is a
separate claim. The discussion of the Mittag-Leffler counterexample supplies
context for the two questions.
-/
theorem main :
    ∀ (I : Type u) [PartialOrder I] [Finite I]
      (C : Type v) [Category.{w} C] [Abelian C] [HasCoproducts.{s} C],
    ∃ D : CohomologicalDeltaFunctor (Iᵒᵖ ⥤ C) C,
      Nonempty (D.T 0 ≅ inverseLimit I C) ∧ D.IsUniversal := by
  sorry

end OMA.S_mo_418643
