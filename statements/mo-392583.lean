import Mathlib

/-!
# MathOverflow 392583

Source: https://mathoverflow.net/questions/392583

The question recalls the well-known fact that the reduction homomorphism
`SL(2, ℤ) → SL(2, ℤ/Nℤ)` is surjective for every positive integer `N`
(and asks for an algebro-geometric proof of it). We formalize the underlying
mathematical claim: for every positive integer `N`, the group homomorphism
induced on special linear groups by the ring map `ℤ → ZMod N` is surjective.
-/

namespace OMA.S_mo_392583

/-- For every positive integer `N`, reduction mod `N` maps `SL(2, ℤ)` onto
`SL(2, ZMod N)`. -/
theorem main : ∀ N : ℕ, 0 < N →
    Function.Surjective
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
        Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) := by
  sorry

end OMA.S_mo_392583
