import Mathlib

/-!
# The precompact-or-ambitable question

Sources: https://arxiv.org/abs/2606.06000 and https://arxiv.org/abs/0803.3405.

We use the definition of ambitability by continuous right-invariant pseudometrics.
The orbit consists of right translates, and its closure is taken in the product
topology on real-valued functions. Precompactness is total boundedness for the
right uniformity of the group.
-/

namespace OMA.S_arxiv_2606_06000

/-- A continuous, right-invariant real-valued pseudometric on a topological group. -/
structure RightPseudometric (G : Type*) [Group G] [TopologicalSpace G] where
  dist : G → G → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  rightInvariant : ∀ x y a, dist (x * a) (y * a) = dist x y
  continuous_dist : Continuous (fun p : G × G => dist p.1 p.2)

def Ambitable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ d : RightPseudometric G, ∃ h : G → ℝ,
    (∃ B : ℝ, ∀ x, |h x| ≤ B) ∧
    @UniformContinuous G ℝ (IsTopologicalGroup.rightUniformSpace G) _ h ∧
    {f : G → ℝ | (∀ x, |f x| ≤ 1) ∧ (∀ x y, |f x - f y| ≤ d.dist x y)} ⊆
      closure (Set.range fun a : G => fun x : G => h (x * a))

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ∨ Ambitable G := by
  sorry

end OMA.S_arxiv_2606_06000
