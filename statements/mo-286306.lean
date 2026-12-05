import Mathlib

/-!
Source: https://mathoverflow.net/questions/286306
Formalization: AI-generated with Codex, submitted by @Genbox.

For a chain complex over an integral domain with torsion-free chain groups,
if ∂c = r b and r ≠ 0, then b is a cycle. If a lift c is changed by r u,
the corresponding b changes by the boundary ∂u. Taking r=p^k gives the
basic cycle and lift-independence checks for the proposed higher Bockstein
formula. Quotient homology and the connecting homomorphism are not built.
-/
namespace OMA.S_mo_286306

theorem main : ∀ {R A B C : Type*} [CommRing R] [IsDomain R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C] [NoZeroSMulDivisors R B] [NoZeroSMulDivisors R C] (d₁ : A →ₗ[R] B) (d₀ : B →ₗ[R] C) (r : R) (hr : r ≠ 0) (chain : ∀ x, d₀ (d₁ x) = 0) (c c' u : A) (b b' : B) (h : d₁ c = r • b) (h' : d₁ c' = r • b') (hc : c' = c + r • u),
    d₀ b = 0 ∧ b' = b + d₁ u := by
  sorry

end OMA.S_mo_286306
