import Mathlib
/-! # Scalar ASEP scattering factors
For the scalar S-factor displayed in the question, opposite exchanges multiply
to 1 when both denominators are nonzero. The three-factor Yang–Baxter relation
is also recorded; it holds because these factors are complex scalars.
Source: https://mathoverflow.net/questions/255022
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_255022
noncomputable def S (p q x y : ℂ) : ℂ := -(p+q*x*y-x)/(p+q*x*y-y)
theorem main : ∀ p q x y z : ℂ,
  p+q*x*y-y ≠ 0 → p+q*x*y-x ≠ 0 →
  S p q x y * S p q y x = 1 ∧
  S p q x y * S p q x z * S p q y z =
    S p q y z * S p q x z * S p q x y := by sorry
end OMA.S_mo_255022