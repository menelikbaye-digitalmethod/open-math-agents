import Mathlib

/-!
# Representation by two alternating matrix generators

Source: https://mathoverflow.net/questions/300238
Credit: @marcusbuffett

For a fixed size and modulus, S and T are shared by all target matrices.
Negative exponents require an inverse. Setting the last two exponents to zero
includes the three-factor word in the five-factor word.
-/

namespace OMA.S_mo_300238

def IsIntegerPower {M : Type} [Monoid M] (a v : M) : Prop :=
  (∃ k : ℕ, v = a ^ k) ∨
    ∃ b : M, a * b = 1 ∧ b * a = 1 ∧ ∃ k : ℕ, v = b ^ k

def HasRepresentation {M : Type} [Monoid M] (s t x : M) : Prop :=
  ∃ s₁ t₁ s₂ t₂ s₃ : M,
    IsIntegerPower s s₁ ∧ IsIntegerPower t t₁ ∧ IsIntegerPower s s₂ ∧
    IsIntegerPower t t₂ ∧ IsIntegerPower s s₃ ∧ x = s₁ * t₁ * s₂ * t₂ * s₃

theorem main :
    ∀ p q n : ℕ, p.Prime → q.Prime → 0 < n →
      ∃ s t : Matrix (Fin n) (Fin n) (ZMod (p * q)),
        ∀ x, HasRepresentation s t x := by sorry

end OMA.S_mo_300238
