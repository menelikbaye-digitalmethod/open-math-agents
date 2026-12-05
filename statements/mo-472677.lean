import Mathlib

/-!
# Does every SES of injective bounded cochain complexes split?

Source: https://mathoverflow.net/questions/472677 (Ondrej Draganov, 5 June 2024)
Credit: @sobrien032

Question (MathOverflow 472677). Does every short exact sequence of injective bounded cochain
complexes, `0 → I• → J• → K• → 0`, split?

The asker fixes a finite poset `Π` and a field `k`, and takes as objects the finite-dimensional
`k`-representations of `Π` (equivalently, finite-dimensional sheaves on the Alexandrov space of
`Π`, or finite-dimensional modules over the bound quiver algebra of `Π`). An injective cochain
complex means a cochain complex whose every term is an injective object. Degreewise, such a
short exact sequence splits; the question is whether the splittings can be chosen as cochain maps.

`main` states the affirmative answer.

Conventions:
* A representation of the finite poset is a covariant functor `P ⥤ FGModuleCat.{0} k`
  (`P` is the poset `Π` of the question). The poset and the field are types in `Type`:
  every finite poset is order-isomorphic to a `Fin n`, so the splitting claim is unchanged
  by this universe choice. Over a field,
  `FGModuleCat k` is the category of finite-dimensional `k`-vector spaces, which is the first of
  the three equivalent descriptions in the question. The sheaf and bound-quiver-algebra forms are
  not restated: the question identifies them with this representation category, and the opposite
  poset (the variance used for sheaves on upper sets) is again a finite poset, so the universal
  claim is unchanged.
* Cochain complexes are `ℤ`-indexed, with differential raising degree (`CochainComplex`).
* Bounded means both-sided: the complex is zero outside some finite interval of degrees.
* Injective is termwise in the representation category, as the question defines it, rather than
  injective as an object of the category of complexes.
* A short exact sequence splits when it admits a `ShortComplex.Splitting` in the category of
  cochain complexes, i.e. the section and retraction are cochain maps.
* `k` is a commutative field (`Field`). Finite means the underlying type of the poset is finite.
* The aside that each degree splits separately is motivation, not a second claim. Nothing else
  mathematical was dropped.
-/

namespace OMA.S_mo_472677

open CategoryTheory CategoryTheory.Limits

/-- A cochain complex is bounded when it vanishes outside a finite interval of degrees. -/
def IsBounded {C : Type*} [Category C] [HasZeroMorphisms C] (X : CochainComplex C ℤ) : Prop :=
  ∃ a b : ℤ, ∀ n : ℤ, n < a ∨ b < n → IsZero (X.X n)

/-- An injective cochain complex in the sense of the question: every term is injective. -/
def TermwiseInjective {C : Type*} [Category C] [HasZeroMorphisms C]
    (X : CochainComplex C ℤ) : Prop :=
  ∀ n : ℤ, Injective (X.X n)

/-- Every short exact sequence of termwise injective bounded cochain complexes of
finite-dimensional representations of a finite poset splits by cochain maps. -/
theorem main :
    ∀ (P : Type) [PartialOrder P] [Finite P] (k : Type) [Field k]
      (S : ShortComplex (CochainComplex (P ⥤ FGModuleCat.{0} k) ℤ)),
      S.ShortExact →
      IsBounded S.X₁ → IsBounded S.X₂ → IsBounded S.X₃ →
      TermwiseInjective S.X₁ → TermwiseInjective S.X₂ → TermwiseInjective S.X₃ →
      Nonempty S.Splitting := by
  sorry

end OMA.S_mo_472677
