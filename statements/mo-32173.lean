import Mathlib

/-!
# Mitchell's embedding theorem with products and filtered colimits

Source: https://mathoverflow.net/questions/32173
-- Credit: @max-otc

Mitchell's embedding theorem says that every small abelian category `A` has a full,
faithful and exact embedding `V : A ⥤ ModuleCat R` for some ring `R`. Exactness means
`V` preserves finite limits and finite colimits.

The question asks whether the theorem can be improved so that `V` also preserves
(a) arbitrary products and (b) filtered colimits. The answer by Dylan Wilson argues that
the strengthening (a) fails. The claim stated here is the strengthened theorem asked for
in (a) and (b): every small abelian category has a full, faithful, exact embedding into
a category of modules over some ring that also preserves arbitrary products and
filtered colimits.

Conventions: `A` is a small category (objects in `Type u`, morphisms in `Type u`) that is
abelian. `R : Type u` is a ring and the target is `ModuleCat.{u} R`. "Arbitrary products"
means limits of shape `Discrete J` for every `J : Type u`. "Filtered colimits" means
colimits of shape `J` for every small filtered category `J`. Preservation is in the usual
sense, i.e. for those (co)limits that exist in `A`.
-/

universe u

namespace OMA.S_mo_32173

theorem main :
    ∀ (A : Type u) [CategoryTheory.SmallCategory A] [CategoryTheory.Abelian A],
      ∃ (R : Type u) (_ : Ring R) (V : CategoryTheory.Functor A (ModuleCat.{u} R)),
        V.Full ∧ V.Faithful ∧
        CategoryTheory.Limits.PreservesFiniteLimits V ∧
        CategoryTheory.Limits.PreservesFiniteColimits V ∧
        (∀ J : Type u,
          CategoryTheory.Limits.PreservesLimitsOfShape (CategoryTheory.Discrete J) V) ∧
        (∀ (J : Type u) [CategoryTheory.SmallCategory J] [CategoryTheory.IsFiltered J],
          CategoryTheory.Limits.PreservesColimitsOfShape J V) := by
  sorry

end OMA.S_mo_32173
