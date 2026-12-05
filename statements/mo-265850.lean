import Mathlib

/-!
# Alternating bihomomorphism is skew of 2-cocycle - relative situation

Source: https://mathoverflow.net/questions/265850
Credit: @Aryan-Poonacha

The question asks ‘There is a 2-cochain $\kappa \in C^2(G)$, s.t. $d\kappa(g_1,g_2,g_3)=1$ if one of the arguments is in $T$ and moreover, $\Omega(g_1,g_2)=\kappa/\kappa^T(g_1,g_2)$ again if one of the arguments is in $T$.’
Cochains have coefficients in the multiplicative group of nonzero complex numbers, with trivial group action. The first identity states that the coboundary equals one. The closing request for related literature is omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_265850

universe u

theorem main :
  ∀ {G : Type u} [AddCommGroup G] [Finite G]
    (Ω : G → G → ℂˣ),
    (∀ x y z : G, Ω (x + y) z = Ω x z * Ω y z) →
    (∀ x y z : G, Ω x (y + z) = Ω x y * Ω x z) →
    let T : Set G := {t | ∀ g : G, Ω (g + t) (g + t) = Ω g g}
    ∃ κ : G → G → ℂˣ,
      (∀ x y z : G, (x ∈ T ∨ y ∈ T ∨ z ∈ T) →
        κ x y * κ (x + y) z = κ y z * κ x (y + z)) ∧
      (∀ x y : G, (x ∈ T ∨ y ∈ T) → Ω x y = κ x y / κ y x) := by
  sorry

end OMA.S_mo_265850
