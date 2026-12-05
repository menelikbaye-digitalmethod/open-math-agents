import Mathlib

/-!
# A monadic free functor need not be symmetric monoidal

Source: https://mathoverflow.net/questions/501265
Credit: @Aryan-Poonacha

‘Is there always a symmetric monoidal structure on $\mathrm{D}$ such that
the free functor $F$ is symmetric monoidal?’
The answer is stated by existence of a counterexample. Monadicity means that
the comparison functor is an equivalence. A braided strong monoidal functor
between symmetric monoidal categories is a symmetric monoidal functor.
The remarks on uniqueness and Eilenberg–Moore objects of symmetric operads
are omitted. There was no posted answer. The comments were read on 2026-11-29.
The answer and argument follow Adrien's comments of 2025-10-06 at 13:59 and
15:51. The specific exception-monad counterexample and its Lean formalization
are this submission's own.
-/

namespace OMA.S_mo_501265

open CategoryTheory

theorem main :
    ∃ (C D : Type 1) (_ : Category.{0} C) (_ : Category.{0} D)
      (_ : MonoidalCategory C) (_ : SymmetricCategory C)
      (F : C ⥤ D) (U : D ⥤ C) (a : F ⊣ U),
      (Monad.comparison a).IsEquivalence ∧
        ¬ ∃ (_ : MonoidalCategory D) (_ : SymmetricCategory D), Nonempty F.Braided := by
  sorry

end OMA.S_mo_501265
