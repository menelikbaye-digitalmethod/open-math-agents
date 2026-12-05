import Mathlib
/-! # What is a mild sufficient condition on X such that C(X,Y) is sequential?
https://mathoverflow.net/questions/395977

It suffices for the closures of a countable family of compact sets to be cofinal over compact sets. No separation axiom is imposed on the domain.
-/
namespace OMA.S_mo_395977
open Set
theorem main : ∀ (X Y : Type*) [TopologicalSpace X] [MetricSpace Y],
    (∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
      ∀ L : Set X, IsCompact L → ∃ n, L ⊆ closure (K n)) →
    SequentialSpace C(X, Y) := by sorry
end OMA.S_mo_395977
