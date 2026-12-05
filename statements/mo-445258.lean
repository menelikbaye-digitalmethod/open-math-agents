import Mathlib

/-!
# Iterating the dimensional kernel of a metric space

Source: https://mathoverflow.net/questions/445258 (D.S. Lipham, 2023-04-21; CC BY-SA).
Credit: @Toolbloxindex

Fix a natural number $n$ and a separable metric space $X$ of small inductive dimension $n$.
Take the kernel of each subspace to be its points at which its small inductive dimension is
exactly $n$, keeping $n$ fixed. The question is “Is $\Lambda^3(X)=\Lambda^2(X)$?”

Conventions: $n$ ranges over `ℕ`, including zero. The metric and separability use `MetricSpace`
and `TopologicalSpace.SeparableSpace`. Mathlib's `smallInductiveDimension` takes values in
`WithBot ℕ∞`, with bottom for dimension −1. A point has local dimension at most $k$ when it has
arbitrarily small open neighborhoods with frontiers of small inductive dimension strictly less
than $k$. It has local dimension exactly $n$ when the bound holds for $n$ and fails for every
natural $k < n$. Each neighborhood and frontier uses the current subspace topology. Kernels are
sets of points of the original space, so both iterates in the equality are `Set X`.

Not stated here: The observation about weakly $n$-dimensional spaces and the proposed
counterexample in the source answer.
-/

namespace OMA.S_mo_445258

/-- Within `s`, the point `x` has arbitrarily small open neighborhoods whose frontiers
have small inductive dimension strictly below `k`. -/
def hasSmallInductiveDimensionAtMost {X : Type*} [TopologicalSpace X]
    (s : Set X) (x : s) (k : ℕ) : Prop :=
  ∀ V : Set s, (IsOpen V ∧ x ∈ V) →
    ∃ U : Set s, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
      smallInductiveDimension (frontier U) < (k : WithBot ℕ∞)

/-- The points of `s` at which the subspace `s` has small inductive dimension exactly `n`,
viewed as a subset of the original space. -/
def dimensionalKernel {X : Type*} [TopologicalSpace X] (n : ℕ) (s : Set X) : Set X :=
  Subtype.val '' {x : s | hasSmallInductiveDimensionAtMost s x n ∧
    ¬ (∃ k : ℕ, k < n ∧ hasSmallInductiveDimensionAtMost s x k)}

theorem main :
    ∀ (n : ℕ) (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X],
      (smallInductiveDimension X = (n : WithBot ℕ∞)) →
      let secondKernel := dimensionalKernel n (dimensionalKernel n (Set.univ : Set X))
      dimensionalKernel n secondKernel = secondKernel := by
  sorry

end OMA.S_mo_445258
