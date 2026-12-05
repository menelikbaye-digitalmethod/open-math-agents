import Mathlib

/-!
# Lie groupoid extensions and bands: a counterexample
Source: https://mathoverflow.net/questions/354759

Finite groups are zero-dimensional Lie groups, hence give one-object Lie
groupoids. We give a nonrealizable outer action of C₂ on Q₁₆. An outer action
is specified by automorphism representatives `ρ`: its multiplication law holds
modulo inner automorphisms. Such an action specifies the principal Out(Q₁₆)
bundle over the one-object groupoid C₂. An extension realizing it consists of
an injective kernel map, a surjective quotient map, exactness, and the stated
conjugation law modulo inner automorphisms. Allowing an arbitrary kernel
identification accounts for isomorphism, rather than equality, of bands.
Thus the nonexistence below disproves the proposed general existence claim.
-/
namespace OMA.S_mo_354759
abbrev G := QuaternionGroup 4
abbrev B := Multiplicative (ZMod 2)

theorem main :
    ∃ ρ : B → MulAut G,
      ρ 1 = 1 ∧
      (∀ b c : B, ∃ k : G, ∀ g : G,
        ρ b (ρ c g) = k * ρ (b * c) g * k⁻¹) ∧
      ¬ ∃ (X : Type) (_ : Group X) (i : G →* X) (p : X →* B),
        Function.Injective i ∧ Function.Surjective p ∧
        (∀ x : X, p x = 1 ↔ ∃ g : G, i g = x) ∧
        (∀ x : X, ∃ k : G, ∀ g : G,
          x * i g * x⁻¹ = i (k * ρ (p x) g * k⁻¹)) := by
  sorry
end OMA.S_mo_354759
