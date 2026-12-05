import Mathlib

/-!
Source: https://mathoverflow.net/questions/365848
Credit: @joaonevess

Question: Let $X$ be a compact (non Hausdorff) $T_0$ topological space such that for
any subset $\mathcal{A}=\{\mathfrak{x}_\alpha\}_{\alpha\in \Lambda}$
of distinct element of $X$ the set $\{\mathfrak{x}_\beta\}$ is not an open subset of
$\mathcal{A}$ for all but finitely many $\beta\in \Lambda$, when considering
$\mathcal{A}$ as a subspace of $X$. Is there any description or characterization
for such a space?

The answer gives two equivalent descriptions: no topological embedding of the
discrete natural numbers, and every countable sequence of open sets has a member
contained in the union of the other members. The finite set in the first predicate
consists of the points whose singleton is open in the subtype topology.
Non Hausdorff means Hausdorffness is not assumed; the equivalences also hold for
spaces that fail the Hausdorff condition. This question has no numerical data.
-/
namespace OMA.S_mo_365848

open Set Topology

def FewIsolated (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, {x : A | IsOpen ({x} : Set A)}.Finite

def RedundantOpen (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) →
    ∃ k, U k ⊆ ⋃ n : {n : ℕ // n ≠ k}, U n

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T0Space X],
      (FewIsolated X ↔ ¬ ∃ f : ℕ → X, IsEmbedding f) ∧
      (FewIsolated X ↔ RedundantOpen X) := by
  sorry

end OMA.S_mo_365848
