import Mathlib

/-! # Why the definition of Weil cohomology theory needs characteristic zero

Source: https://mathoverflow.net/questions/277581

We use the formulation with hard Lefschetz for every ample line bundle. We
state just its necessary conditions on the projective line: identify its Picard
group with ℤ by degree (n represents O(n)); c₁ is additive, and cupping with
c₁(O(n)) takes H⁰ isomorphically to H² for each positive n. In fact only
injectivity and the nontriviality of H⁰ are needed. -/
namespace OMA.S_mo_277581

theorem main : ∀ (K : Type*) [Field K] (H₀ H₂ : Type*)
    [AddCommGroup H₀] [Module K H₀] [Nontrivial H₀]
    [AddCommGroup H₂] [Module K H₂]
    (c₁ : ℤ →+ H₂) (cup : H₂ →ₗ[K] H₀ →ₗ[K] H₂),
    (∀ n : ℤ, 0 < n → Function.Injective (cup (c₁ n))) → CharZero K := by sorry

end OMA.S_mo_277581
