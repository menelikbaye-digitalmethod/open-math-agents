import Mathlib

/-!
# Homogeneous metrics on compact Lie groups

Source: https://mathoverflow.net/questions/420270 (emiliocba, 2022-04-13; CC BY-SA).
Credit: @Toolbloxindex

For compact connected Lie groups `G`, the selected question is
“Is any homogeneous Riemannian metric on $G$ necessarily isometric to a left-invariant metric on $G$?”
Homogeneity means that for each pair of points there is a Riemannian self-isometry sending
the first point to the second. The target metric is on the same Lie group.

Conventions: The Lie group is a Hausdorff, second-countable real smooth manifold without
boundary with model `EuclideanSpace ℝ (Fin n)`, where `n : ℕ` can be zero. Mathlib's
`LieGroup` supplies smooth multiplication and inversion and a smooth manifold structure,
and `CompactSpace` and `ConnectedSpace` apply to the underlying topology.
Metrics use `Bundle.ContMDiffRiemannianMetric` at smoothness `∞` on the tangent bundle.
Its boundedness condition on the tangent unit balls is automatic in finite dimensions.
A Riemannian isometry is a smooth diffeomorphism whose differential pulls back the
target inner product to the source inner product. Left invariance requires this for
every left multiplication diffeomorphism. The quantification includes semisimple groups
and all other compact connected Lie groups.

Not stated here: The homogeneous-space description by stabilizer quotients, the relation
between left- and right-invariant metrics via inversion, the classification examples and
broader question in the edit, and the comments about diffeomorphic Lie groups.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_420270

section

variable (n : ℕ) (G : Type*) [TopologicalSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [IsManifold (𝓡 n) ∞ G]

/-- A smooth Riemannian metric on the tangent bundle of a real `n`-manifold. -/
abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : G → Type)

variable {n G}

/-- The differential of the diffeomorphism pulls back the target metric to the source metric. -/
def PreservesMetric (g h : SmoothMetric n G) (f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G) : Prop :=
  ∀ (x : G) (v w : TangentSpace (𝓡 n) x),
    h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
      g.inner x v w

end

/-- Left multiplication by a fixed element, as a smooth diffeomorphism of the Lie group. -/
def leftTranslation {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    (a : G) : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G where
  toEquiv := Equiv.mulLeft a
  contMDiff_toFun := contMDiff_mul_left (a := a)
  contMDiff_invFun := contMDiff_mul_left (a := a⁻¹)

theorem main :
    ∀ (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
      (g : SmoothMetric n G),
      ((∀ x y : G, ∃ f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G, PreservesMetric g g f ∧ f x = y) →
        ∃ h : SmoothMetric n G,
          (∀ a : G, PreservesMetric h h (leftTranslation a)) ∧
            (∃ f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G, PreservesMetric g h f)) := by
  sorry

end OMA.S_mo_420270
