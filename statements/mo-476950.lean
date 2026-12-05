import Mathlib

namespace OMA.S_mo_476950

/-- The composite of commuting idempotent complete join homomorphisms is a
projection onto the common fixed points and coequalizes both maps with the identity.
Every complete join homomorphism coequalizing those maps descends uniquely to the
image of the projection, equivalently it is determined there. -/
theorem main : ∀ (X : Type) [CompleteLattice X] (f g : sSupHom X X),
    f.comp f = f → g.comp g = g → f.comp g = g.comp f →
    let p := f.comp g
    p.comp p = p ∧
      Set.range p = {x | f x = x ∧ g x = x} ∧
      p.comp f = p ∧ p.comp g = p ∧
      ∀ (Y : Type) [CompleteLattice Y] (q : sSupHom X Y),
        (q.comp f = q ∧ q.comp g = q) ↔ q.comp p = q := by
  sorry

end OMA.S_mo_476950
