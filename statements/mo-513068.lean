import Mathlib

/-!
# A dichotomy for Banach spaces with a dyadic tree basis

Source: https://mathoverflow.net/questions/513068

Let a Banach space with a dyadic tree basis contain no isomorphic copy of
$\ell^1$. For every closed infinite-dimensional subspace $Y$, the proposed
dichotomy is that some branch projection is bounded below on a closed
infinite-dimensional subspace of $Y$, or that all branch projections are
compact on one common closed infinite-dimensional subspace of $Y$.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_513068

open Filter
open scoped Topology

abbrev Node := List Bool

/-- One node at each level, formed by taking prefixes of an infinite binary sequence. -/
def branch (σ : ℕ → Bool) : Set Node :=
  Set.range fun n : ℕ ↦ List.ofFn fun i : Fin n ↦ σ i

/-- The sets that are required to have uniformly bounded coordinate projections. -/
def IsTreeRegion (S : Set Node) : Prop :=
  (∃ n : ℕ, S = {t | t.length ≤ n}) ∨
    (∃ s : Node, S = {t | ∃ u : Node, t = s ++ u}) ∨
    (∃ (n : ℕ) (σ : Fin n → ℕ → Bool), S = ⋃ i, branch (σ i))

/-- A Schauder basis indexed by tree nodes with uniformly bounded tree projections.
The enumeration specifies the order of its convergent partial sums. -/
structure TreeBasis (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  vector : Node → E
  coord : Node → E →L[𝕜] 𝕜
  enumeration : ℕ ≃ Node
  biorthogonal : ∀ s t : Node, coord s (vector t) = if s = t then 1 else 0
  expansion : ∀ x : E,
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, coord (enumeration i) x • vector (enumeration i))
      atTop (𝓝 x)
  projection : ∀ S : Set Node, IsTreeRegion S → E →L[𝕜] E
  projection_coord : ∀ S hS x t,
    (t ∈ S → coord t (projection S hS x) = coord t x) ∧
      (t ∉ S → coord t (projection S hS x) = 0)
  uniform_bound : ∃ C : ℝ, ∀ S hS, ‖projection S hS‖ ≤ C

/-- The branch projection is one of the finite-union projections with one branch. -/
noncomputable def TreeBasis.projectBranch {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (B : TreeBasis 𝕜 E) (σ : ℕ → Bool) : E →L[𝕜] E :=
  B.projection (branch σ) (Or.inr (Or.inr ⟨1, fun _ ↦ σ, by ext t; simp⟩))

theorem main :
    ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
      ∀ B : TreeBasis 𝕜 E,
        (¬ ∃ W : Submodule 𝕜 E, IsClosed (W : Set E) ∧
          Nonempty (lp (fun _ : ℕ ↦ 𝕜) 1 ≃L[𝕜] W)) →
        ∀ Y : Submodule 𝕜 E, IsClosed (Y : Set E) → ¬ FiniteDimensional 𝕜 Y →
          (∃ (σ : ℕ → Bool) (W : Submodule 𝕜 E), W ≤ Y ∧
            IsClosed (W : Set E) ∧ ¬ FiniteDimensional 𝕜 W ∧
            ∃ c : ℝ, 0 < c ∧ ∀ w : W, c * ‖w‖ ≤ ‖B.projectBranch σ (w : E)‖) ∨
          ∃ Z : Submodule 𝕜 E, Z ≤ Y ∧ IsClosed (Z : Set E) ∧ ¬ FiniteDimensional 𝕜 Z ∧
            ∀ σ : ℕ → Bool, IsCompactOperator (fun z : Z ↦ B.projectBranch σ (z : E)) := by
  sorry

end OMA.S_mo_513068
