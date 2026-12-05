import Mathlib

/-! # Question on GSpin-Valued L-parameters
https://mathoverflow.net/questions/391422

Transporter/double-coset description in a faithful realization: take G to be
GL of the spin module and H the spin image, identified with GSpin by the
spin embedding. The three clauses give representatives, exhaustivity, and
the precise equivalence relation on representatives of the fiber.
-/
namespace OMA.S_mo_391422

theorem main : ∀ (Γ G : Type*) [Group Γ] [TopologicalSpace Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (ρ : Γ → G) (_ : Continuous ρ),
    ∃ F : {a : G // ∀ γ, a * ρ γ * a⁻¹ ∈ H} → {f : Γ → H // Continuous f},
      (∀ a γ, ((F a).1 γ : G) = a.1 * ρ γ * a.1⁻¹) ∧
      (∀ f : {f : Γ → H // Continuous f},
        (∃ a : G, ∀ γ, (f.1 γ : G) = a * ρ γ * a⁻¹) →
        ∃ a, F a = f) ∧
      (∀ a b, (∃ h : H, ∀ γ, (F b).1 γ = h * (F a).1 γ * h⁻¹) ↔
        ∃ (h : H) (c : G), (∀ γ, c * ρ γ = ρ γ * c) ∧
          b.1 = (h : G) * a.1 * c) := by sorry

end OMA.S_mo_391422
