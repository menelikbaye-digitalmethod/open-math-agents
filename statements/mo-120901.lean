import Mathlib

/-! # Group Representations and Holomorphic Vectors Bundles over Homogeneous Spaces
Source: https://mathoverflow.net/questions/120901

A sufficient bundle-level hypothesis is a holomorphic, fiberwise-linear lift
of the group action. The resulting representation is constructed on all
holomorphic sections; compactness and homogeneity are not needed for this
construction. A holomorphic action on the base alone is not assumed to supply
a lift to an arbitrary bundle.
-/

open Bundle
open scoped Manifold ContDiff
namespace OMA.S_mo_120901

theorem main : ∀
    {G M V F : Type*} [Group G] [MulAction G M]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace V M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ⊤ F E (𝓘(ℂ, V))]
    (base_hol : ∀ g : G, ContMDiff (𝓘(ℂ, V)) (𝓘(ℂ, V)) ⊤ (fun x : M => g • x))
    (L : ∀ (g : G) (x : M), E x →ₗ[ℂ] E (g • x))
    (lift_hol : ∀ g : G, ContMDiff ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ((𝓘(ℂ, V)).prod (𝓘(ℂ, F))) ⊤
      (fun p : TotalSpace F E => TotalSpace.mk (g • p.proj) (L g p.proj p.snd) : TotalSpace F E → TotalSpace F E))
    (lift_one : ∀ p : TotalSpace F E,
      (TotalSpace.mk ((1 : G) • p.proj) (L 1 p.proj p.snd) : TotalSpace F E) = p)
    (lift_mul : ∀ (g h : G) (p : TotalSpace F E),
      (TotalSpace.mk ((g * h) • p.proj) (L (g * h) p.proj p.snd) : TotalSpace F E) =
        TotalSpace.mk (g • (h • p.proj)) (L g (h • p.proj) (L h p.proj p.snd))),
    ∃ ρ : Representation ℂ G (ContMDiffSection (𝓘(ℂ, V)) F ⊤ E),
      ∀ g s x, (TotalSpace.mk x (ρ g s x) : TotalSpace F E) =
        TotalSpace.mk (g • (g⁻¹ • x)) (L g (g⁻¹ • x) (s (g⁻¹ • x))) := by sorry

end OMA.S_mo_120901
