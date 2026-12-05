import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 249252: Ext^1 for a local finite dimensional selfinjective algebra

Source: https://mathoverflow.net/questions/249252
Credit: @scipher888

Question: Is there a finitely generated non-projective module `M` over a finite-dimensional
local self-injective `K`-algebra `A` with `Ext_A^1(M, M) = 0`?
-/

namespace OMA.S_mo_249252

open CategoryTheory CategoryTheory.Abelian

set_option maxHeartbeats 400000 in
theorem main :
    ∃ (K : Type) (_ : Field K)
      (A : Type) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A)
      (_ : IsLocalRing A) (_ : Module.Injective A A)
      (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
      ¬ Module.Projective A M ∧
      letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
      Subsingleton (Ext.{0} (ModuleCat.of A M) (ModuleCat.of A M) 1) := by
  sorry

end OMA.S_mo_249252
