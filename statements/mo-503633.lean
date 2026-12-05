import Mathlib

/-!
# Is there a topological space with this anti-normality type property?

Source: https://mathoverflow.net/questions/503633
Credit: @Aryan-Poonacha

Quoted ask: Q. Is there a T_{3.5} topological space X such that for any basis 𝓑 on X, there
exists U ∈ 𝓑 and closed set F ⊆ X with closure(U) ∩ F = ∅ such that U and F are not completely
separated?
The question defines: two sets A, B ⊆ X are called completely separated when there is continuous
f : X → [0, 1] with f(A) ⊆ {0} and f(B) ⊆ {1}.

Left out: nothing.

Reading. T_{3.5} is Mathlib's `T35Space` (T0 and completely regular, the Tychonoff property).
A basis is a topological basis, Mathlib's `IsTopologicalBasis`. The space is a type in `Type`.

Answer: yes. One example: in K × ℝ × ℝ, with K = {0, 1}^ℝ the product of discrete two-point
spaces, take the subspace of the points (z, s, t) with z ≠ 0 or s irrational. Every basis must
contain an open U around (0, √2, 0) inside the region t < 1, and such a U is not completely
separated from a suitable closed sequence of points (0, s_n, b_n + 1/(n+1)) above it.

I read the question page on 2026-11-29 (UTC). It had no answers and no comments. The answer and
the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_503633

open TopologicalSpace

/-- Two sets are completely separated when some continuous `f : X → [0, 1]` maps the first into
`{0}` and the second into `{1}`. -/
def CompletelySeparated {X : Type} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ f : X → unitInterval, Continuous f ∧ f '' A ⊆ {0} ∧ f '' B ⊆ {1}

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      ∀ 𝓑 : Set (Set X), IsTopologicalBasis 𝓑 →
        ∃ U ∈ 𝓑, ∃ F : Set X, IsClosed F ∧ closure U ∩ F = ∅ ∧ ¬ CompletelySeparated U F := by
  sorry

end OMA.S_mo_503633
