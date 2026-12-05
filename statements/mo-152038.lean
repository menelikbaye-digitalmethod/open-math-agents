import Mathlib

/-! # Model structure on stacks
Source: https://mathoverflow.net/questions/152038

For the terminal site, stacks in groupoids are groupoids and local weak
 equivalences are equivalences of groupoids. We state the obstruction to a
 model structure already at its cofibration–trivial fibration factorization
 axiom. Monomorphisms here are categorical monomorphisms in the ordinary
 category of groupoids and strict functors.
-/

namespace OMA.S_mo_152038
open CategoryTheory

theorem main :
    ¬ (∀ (X Y : Grpd.{0, 0}) (f : X ⟶ Y),
      ∃ (Z : Grpd.{0, 0}) (i : X ⟶ Z) (p : Z ⟶ Y),
        Mono i ∧ Functor.IsEquivalence p ∧ i ≫ p = f) := by sorry

end OMA.S_mo_152038
