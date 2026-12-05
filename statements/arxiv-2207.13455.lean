import Mathlib

/-!
# Stäckel-compact spaces are countably compact

arXiv 2207.13455 (Compactness and Symmetric Well Orders) calls a Hausdorff space `X`
Stäckel-compact if there is a linear ordering `≼` of `X` such that every non-empty closed
subset of `X` has a `≼`-least and a `≼`-greatest element (a topological version of Stäckel's
1907 characterization of finite sets). The paper shows that compact spaces are
Stäckel-compact and that Stäckel-compact spaces are countably compact, and asks whether
Stäckel-compactness is equivalent to countable compactness. This file states the second
implication: every Stäckel-compact Hausdorff space is countably compact, that is, every
countable open cover has a finite subcover.
-/

namespace OMA.S_arxiv_2207_13455

universe u

/-- `X` is Stäckel-compact: some linear order `le` on `X` gives every non-empty closed set a
least and a greatest element. -/
def IsStackelCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ le : X → X → Prop, IsLinearOrder X le ∧ ∀ F : Set X, IsClosed F → F.Nonempty →
    (∃ a ∈ F, ∀ c ∈ F, le a c) ∧ (∃ b ∈ F, ∀ c ∈ F, le c b)

/-- `X` is countably compact: every countable open cover `U 0, U 1, …` has a finite
subcover `U 0, …, U (N - 1)`. -/
def IsCountablyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n) = Set.univ →
    ∃ N : ℕ, (⋃ n < N, U n) = Set.univ

/-- Every Stäckel-compact Hausdorff space is countably compact (arXiv 2207.13455). -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
    IsStackelCompact X → IsCountablyCompact X := by sorry

end OMA.S_arxiv_2207_13455
