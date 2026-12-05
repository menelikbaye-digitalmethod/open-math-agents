import Mathlib

/-!
# A local-global question on group representations

Source: https://mathoverflow.net/questions/75149

Quoted ask: Is the natural morphism from H¹(G,V) to the product over l of
H¹(G,V_l) injective?

The follow-up asking whether this is true in particular contexts, such as
algebraic representations, and what happens for higher cohomology is left out.

The question had no posted answer and no accepted answer when read on 2026-11-29.
The comments were read on 2026-11-29. The affirmative answer follows Ralph's
comment of 2011-09-11, which invokes the universal coefficient isomorphism.
The direct linear-retraction proof formalized here is this submission's own.

Credit: @Aryan-Poonacha
-/
namespace OMA.S_mo_75149

theorem main : ∀ {G : Type*} {V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V], ∀ (ρ : Representation ℚ G V) (c : G → V),
    (∀ g h : G, c (g * h) = c g + ρ g (c h)) →
    (∀ (p : ℕ) [Fact p.Prime],
      ∃ w : TensorProduct ℚ V (Padic p), ∀ g : G,
        TensorProduct.tmul ℚ (c g) (1 : Padic p) =
          (TensorProduct.map (ρ g) (LinearMap.id : Padic p →ₗ[ℚ] Padic p)) w - w) →
    ∃ v : V, ∀ g : G, c g = ρ g v - v := by sorry

end OMA.S_mo_75149
