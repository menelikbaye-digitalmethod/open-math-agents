import Mathlib
/-! # Can one determine the 2-adic lattice from the values of its discriminant form?
https://mathoverflow.net/questions/156803

Non-identifiability already in minimal rank one. For Gram coefficient `2*u` with `u` a unit, the dual is (1/2) Z₂; its quotient by Z₂ is Z/2. The norm of the representative x/2 is u*x²/2. We encode its class modulo 2 by its numerator modulo 4 (the embedding into Q/2Z sends t to t/2). -/
namespace OMA.S_mo_156803
abbrev R := ℤ_[2]
noncomputable def discr (u : Rˣ) (x : ZMod 2) : ZMod 4 := PadicInt.toZModPow 2 (u : R) * (x.val : ZMod 4)^2
/-- Even the labelled values can coincide for inequivalent minimal-rank lattices. -/
theorem main : ∃ u v : Rˣ, discr u = discr v ∧ ¬ ∃ e : R ≃ₗ[R] R, ∀ x : R, 2*(u:R)*x^2 = 2*(v:R)*(e x)^2 := by sorry
end OMA.S_mo_156803
