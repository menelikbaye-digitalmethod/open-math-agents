import Mathlib

/-!
# View a Dirichlet character as a character of the Galois group

Source: https://mathoverflow.net/questions/342268
Credit: @harryxo

How does a Dirichlet character modulo a positive integer N, with values in
the units of the algebraic closure of ℚ, naturally give a character
of the absolute Galois group of ℚ?

Formalization notes:
* As in Section 2 of Lang's paper, the Dirichlet character is a homomorphism
  from the units of ℤ/Nℤ to the units of the algebraic closure of ℚ.
* The cyclotomic interpretation in the source discussion determines the
  Galois character by its value on each automorphism. If the automorphism
  sends a primitive Nth root ζ to ζ^a, that value is χ(a).
  The condition ranges over every primitive root, so it requires the same
  character for every choice of root. The natural exponent is the least
  nonnegative representative of a.
* A disproof would give a positive modulus and character for which no unique
  Galois character satisfies this characterization.
-/

namespace OMA.S_mo_342268

theorem main : ∀ (N : ℕ) [NeZero N]
    (χ : (ZMod N)ˣ →* (AlgebraicClosure ℚ)ˣ),
    ∃! ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (AlgebraicClosure ℚ)ˣ,
      ∀ (ζ : AlgebraicClosure ℚ), IsPrimitiveRoot ζ N →
        ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (a : (ZMod N)ˣ),
          σ ζ = ζ ^ (a : ZMod N).val → ρ σ = χ a := by
  sorry

end OMA.S_mo_342268
