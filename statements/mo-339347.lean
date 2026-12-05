import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 339347: Extreme no loop conjecture for group algebras

Source: https://mathoverflow.net/questions/339347
Credit: @scipher888

Question: Let `A = K[G]` be the group algebra of a finite group `G` over a field `K`,
and let `S` be a simple `A`-module. Does `Ext_A^1(S, S) ≠ 0` imply `Ext_A^i(S, S) ≠ 0`
for all `i > 0`?
-/

namespace OMA.S_mo_339347

open CategoryTheory CategoryTheory.Abelian

set_option maxHeartbeats 400000 in
theorem main :
    ∀ (K : Type) [Field K] (G : Type) [Group G] [Fintype G]
      (S : Type) [AddCommGroup S] [Module (MonoidAlgebra K G) S]
      [IsSimpleModule (MonoidAlgebra K G) S],
      letI : HasExt.{0} (ModuleCat.{0} (MonoidAlgebra K G)) :=
        hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (MonoidAlgebra K G))
      let M : ModuleCat.{0} (MonoidAlgebra K G) := ModuleCat.of (MonoidAlgebra K G) S
      Nontrivial (Ext.{0} M M 1) →
      ∀ i : ℕ, 0 < i → Nontrivial (Ext.{0} M M i) := by
  sorry

end OMA.S_mo_339347
