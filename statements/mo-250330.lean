import Mathlib

/-!
Source: https://mathoverflow.net/questions/250330
Formalization: AI-generated with Codex, submitted by @Genbox.

For the twisted cubic (g,d,r)=(0,3,3), the question's dimension count gives
three quadrics and its proposed minimum equals zero. The three independent
quadrics below vanish on every point [1:t:t²:t³], an injectively parametrized
curve, so their common base locus contains a curve. We formalize the explicit
quadrics, independence and affine parametrization; projective dimension and
the general-curve identification are not constructed.
-/
namespace OMA.S_mo_250330

def Q₁ (z : Fin 4 → ℂ) : ℂ := z 0 * z 2 - z 1^2
def Q₂ (z : Fin 4 → ℂ) : ℂ := z 0 * z 3 - z 1 * z 2
def Q₃ (z : Fin 4 → ℂ) : ℂ := z 1 * z 3 - z 2^2

theorem main :
    (∀ t : ℂ, Q₁ ![1,t,t^2,t^3] = 0 ∧ Q₂ ![1,t,t^2,t^3] = 0 ∧ Q₃ ![1,t,t^2,t^3] = 0) ∧
    Function.Injective (fun t : ℂ => ![1,t,t^2,t^3]) ∧
    (∀ a b c : ℂ, (∀ z, a * Q₁ z + b * Q₂ z + c * Q₃ z = 0) → a = 0 ∧ b = 0 ∧ c = 0) := by
  sorry

end OMA.S_mo_250330