import Mathlib
/-! # If two group actions lead to the same orbifold, are they conjugate?
Source: https://mathoverflow.net/questions/310768

Use the principal bibundle description of equivalence of discrete action orbifolds. The anchors of this bibundle are smooth covering local diffeomorphisms; smoothness detection records their local smooth invertibility. Both actions are written on the left, by inverting the usual right action. Proper discontinuity is unnecessary once the principal bibundle is supplied.
-/
namespace OMA.S_mo_310768
open scoped ContDiff Manifold
structure Anchor {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] (P : Type*) [TopologicalSpace P] [ChartedSpace E P] where
  map : C(P,M)
  onto : Function.Surjective map
  cov : IsCoveringMap map
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ map
  detect : ∀ s : C(M,P), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (map ∘ s) → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s

theorem main : ∀ {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [TopologicalSpace P] [ChartedSpace E P] (G H : Subgroup (Equiv.Perm M)) (gs : ∀ g : G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (g.val : M → M)) (hs : ∀ h : H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (h.val : M → M)) (a b : Anchor (E := E) (M := M) P) (L : G →* Homeomorph P P) (R : H →* Homeomorph P P), (∀ g x, a.map (L g x) = g.val (a.map x)) → (∀ g x, b.map (L g x) = b.map x) → (∀ h x, a.map (R h x) = a.map x) → (∀ h x, b.map (R h x) = h.val (b.map x)) → (∀ g h x, L g (R h x) = R h (L g x)) → (∀ x y, b.map x = b.map y → ∃! g, L g x = y) → (∀ x y, a.map x = a.map y → ∃! h, R h x = y) → ∃ F : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞, ∀ k : Equiv.Perm M, k ∈ H ↔ F.toEquiv.trans (k.trans F.toEquiv.symm) ∈ G := by sorry
end OMA.S_mo_310768
