import Mathlib

namespace OMA.S_mo_257424

/-- Left Artinian rings give a sufficient condition for the rank inequality
at a term of an exact sequence of finite free left modules. The argument
uses the positive finite composition length of the left regular module. -/
theorem main :
    ∀ (R : Type*) [Ring R] [Nontrivial R] [IsArtinianRing R] (a b c : ℕ)
      (f : (Fin a → R) →ₗ[R] (Fin b → R)) (g : (Fin b → R) →ₗ[R] (Fin c → R)),
      Function.Exact f g → b ≤ a + c := by
  sorry

end OMA.S_mo_257424
