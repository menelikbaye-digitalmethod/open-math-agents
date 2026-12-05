import Mathlib

/-!
# Isomorphisms of compact groups with faithful orthogonal representations

Zhen Huan, *Almost Global Homotopy Theory*, Lemma 2.2.
https://arxiv.org/abs/1809.08921

A D-isomorphism consists of two mutually inverse morphisms. Their linear
embeddings have full image, so their contravariant group components are defined
on the entire opposite groups. The lemma identifies the existence of these
morphisms with that of an isometric intertwiner along a group isomorphism.
-/

namespace OMA.S_arxiv_1809_08921

variable {G H V W : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Inverse pairs of D-morphisms in the full-image form of Definition 2.1. -/
def IsomorphicInD (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (τ : H →* (W ≃ₗᵢ[ℝ] W)) : Prop :=
  ∃ (f : V →ₗᵢ[ℝ] W) (f' : W →ₗᵢ[ℝ] V) (u : H →ₜ* G) (u' : G →ₜ* H),
    Function.LeftInverse f' f ∧ Function.RightInverse f' f ∧
    Function.LeftInverse u u' ∧ Function.RightInverse u u' ∧
    (∀ h v, f (ρ (u h) v) = τ h (f v)) ∧
    (∀ g w, f' (τ (u' g) w) = ρ g (f' w))

theorem main : ∀ (G H V W : Type*) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (τ : H →* (W ≃ₗᵢ[ℝ] W)),
    Function.Injective ρ → Function.Injective τ →
    Continuous (fun p : G × V => ρ p.1 p.2) →
    Continuous (fun p : H × W => τ p.1 p.2) →
    (IsomorphicInD ρ τ ↔ ∃ (u : G ≃ₜ* H) (f : V ≃ₗᵢ[ℝ] W),
      ∀ g v, f (ρ g v) = τ (u g) (f v)) := by
  sorry

end OMA.S_arxiv_1809_08921
