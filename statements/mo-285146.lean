import Mathlib

/-!
# Noetherian rings as images of finite products of Noetherian domains

Source: https://mathoverflow.net/questions/285146
Credit: @petepp2

By a theorem of Hungerford, every principal ideal ring is a homomorphic image of a finite direct
product of PIDs. Is every (commutative) Noetherian ring a homomorphic image of a finite direct
product of Noetherian domains? (Not every Noetherian ring is a quotient of a single Noetherian
domain.) We state the positive answer.
-/

namespace OMA.S_mo_285146

/-- MathOverflow 285146: every Noetherian ring is a quotient of a finite product of Noetherian
domains. -/
theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    ∃ (n : ℕ) (D : Fin n → Type) (_ : ∀ i, CommRing (D i)) (_ : ∀ i, IsDomain (D i))
      (_ : ∀ i, IsNoetherianRing (D i)) (f : (∀ i, D i) →+* R), Function.Surjective f := by
  sorry

end OMA.S_mo_285146
