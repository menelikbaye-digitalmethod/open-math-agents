import Mathlib

/-!
# Continuity across a closed set with clopen complementary pieces

Rodrigo Hernández-Gutiérrez and Alfredo Zaragoza,
*A characterization of the product of the rational numbers and complete
Erdős space*, Lemma 4.7.
https://arxiv.org/abs/2103.00102

A positive function equals one on a closed set and is continuous on
each clopen piece of its complement. If the suprema of its absolute
logarithm on those pieces tend to zero, the function is continuous
everywhere. The argument applies to any compact space, including the
Cantor space in the lemma.
-/

namespace OMA.S_arxiv_2103_00102

open Filter
open scoped Topology

noncomputable def logBound {X : Type*} (α : X → ℝ) (V : Set X) : ℝ :=
  sSup (insert 0 ((fun x => |Real.log (α x)|) '' V))

theorem main : ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (F : Set X) (V : ℕ → Set X) (α : X → ℝ),
    IsClosed F → (∀ n, IsClopen (V n) ∧ (V n).Nonempty) →
    Pairwise (fun i j => Disjoint (V i) (V j)) → (⋃ n, V n) = Fᶜ →
    (∀ x, 0 < α x) → (∀ x ∈ F, α x = 1) →
    Tendsto (fun n => logBound α (V n)) atTop (𝓝 0) →
    (∀ n, ContinuousOn α (V n)) → Continuous α := by
  sorry

end OMA.S_arxiv_2103_00102
