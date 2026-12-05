import Mathlib

/-!
# MathOverflow 272537

Source: https://mathoverflow.net/questions/272537

In Palamodov's sense (as used by Wengenroth), an additive category is
semi-abelian if every morphism has a kernel and a cokernel and the
canonical comparison from the coimage (cokernel of the kernel) to the
image (kernel of the cokernel) is both monic and epic. The post asks
whether such categories are regular, in the weakest reasonable sense:
do pullbacks along strong epimorphisms exist? (It also asks about
regular epi–mono factorisations; only the weakest form is formalized
here.)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.S_mo_272537

universe v u

/-- Palamodov's notion of a semi-abelian additive category: kernels
and cokernels exist, and the coimage–image comparison is mono and
epi. -/
def IsPalamodovSemiAbelian (C : Type u) [Category.{v} C] [Preadditive C]
    [HasKernels C] [HasCokernels C] : Prop :=
  ∀ {A B : C} (f : A ⟶ B),
    Mono (coimageImageComparison f) ∧ Epi (coimageImageComparison f)

/-- Do pullbacks along strong epimorphisms exist in a Palamodov
semi-abelian category? -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C]
      [HasKernels C] [HasCokernels C],
      IsPalamodovSemiAbelian C →
        ∀ {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y),
          StrongEpi f → HasPullback f g := by
  sorry

end OMA.S_mo_272537
