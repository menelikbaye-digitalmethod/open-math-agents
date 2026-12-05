import Mathlib

/-! Source: https://mathoverflow.net/questions/470893 -/

namespace OMA.S_mo_470893

/-- Crossed homomorphisms are exactly morphisms from the identity on G to
the semidirect-product projection in the slice category of groups over G.
The multiplication on Multiplicative A is the original addition on A. -/
theorem main :
    ∀ {G A : Type} [Group G] [AddGroup A]
      (α : G →* MulAut (Multiplicative A)) (f : G → A),
      (∀ g h, f (g * h) = f g + (α g (Multiplicative.ofAdd (f h))).toAdd) ↔
        ∃! s : G →* (Multiplicative A ⋊[α] G),
          SemidirectProduct.rightHom.comp s = MonoidHom.id G ∧
            ∀ g, (s g).left.toAdd = f g := by sorry

end OMA.S_mo_470893
