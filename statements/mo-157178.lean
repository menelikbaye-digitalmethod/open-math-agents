import Mathlib

/-!
# Adjoint orbit of two vectors

Source: https://mathoverflow.net/questions/157178 (Pierre Simon, 2014-02-10; CC BY-SA).
Credit: @Toolbloxindex

For two distinct unit vectors and a hyperplane with normal vector in the Lie algebra of a simple compact real Lie group, the source asks: Given this data, can one always find an element $g\in G$ such that $Ad_g u$ and $Ad_g v$ fall on different sides of $H$? The statement asserts that one group element makes the product of the two adjoint images' inner products with the normal strictly negative.

Conventions: The base field is ℝ. The group is a compact Hausdorff smooth Lie group with a finite-dimensional real model and no boundary, using Mathlib's `LieGroup`. Simplicity means that the group is connected and nonabelian and its proper closed normal subgroups are discrete. The Lie algebra as a vector space is Mathlib's `TangentSpace` at the identity, and `mfderiv` of conjugation by the given group element gives the adjoint operator. The inner product is an arbitrary symmetric positive-definite real bilinear form. A vector is unit when its pairing with itself is 1. The hyperplane is a real `Submodule` equal to the kernel of pairing with the specified nonzero normal vector. The claimed separation is the strict sign inequality from the source.

Not stated here: The Schur orthogonality argument for the negative-inner-product case and the related comments.
-/

namespace OMA.S_mo_157178

open scoped Manifold ContDiff

/-- The connected simple Lie group convention, which permits a discrete center. -/
def IsSimpleLieGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ConnectedSpace G ∧
    (∃ x y : G, x * y ≠ y * x) ∧
    (∀ N : Subgroup G, ((N.Normal ∧ IsClosed (N : Set G)) →
      (DiscreteTopology N ∨ N = ⊤)))

/-- The adjoint operator is the derivative at the identity of conjugation by `g`. -/
noncomputable def adjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (g : G) :
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h * g⁻¹) (1 : G)

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
      (IsSimpleLieGroup G →
        let L := TangentSpace 𝓘(ℝ, E) (1 : G)
        ∀ B : LinearMap.BilinForm ℝ L,
          ((B.IsSymm ∧ (∀ x : L, (x ≠ 0 → 0 < B x x))) →
            ∀ u v : L,
              ((u ≠ v ∧ B u u = 1 ∧ B v v = 1) →
                ∀ (H : Submodule ℝ L) (w : L),
                  ((w ≠ 0 ∧ H = LinearMap.ker (B w)) →
                    ∃ g : G, B (adjoint (E := E) g u) w *
                      B (adjoint (E := E) g v) w < 0)))) := by
  sorry

end OMA.S_mo_157178
