import Mathlib

/-!
# Images of universally measurable sets of reals under measurable functions

Source: https://mathoverflow.net/questions/484931

The question: let `X ⊆ ℝ` be a universally measurable set and `f : X → ℝ` a measurable function.
Show that `f(X)` is universally measurable.

`main` is the claim the asker wants to show, stated for all `X` and all `f`:
for every universally measurable `X ⊆ ℝ` and every measurable `f : X → ℝ`, the image `f(X)`
(the range of `f`) is universally measurable.  (The remaining parts of the question, a criterion of
Sazonov with perfect measures and a lemma on countably generated spaces, are tools the asker quotes,
not the claim asked.)

Conventions.
* A set `s ⊆ ℝ` is universally measurable when it is measurable for the completion of every finite
  Borel measure on `ℝ`: for every finite measure `μ` on the Borel sigma-algebra of `ℝ`, `s` differs
  from a Borel set by a `μ`-null set (`MeasureTheory.NullMeasurableSet s μ`).  Finite measures give
  the same class of sets as sigma-finite ones.
* `X` is given the sigma-algebra induced from the Borel sigma-algebra of `ℝ` (the subtype instance,
  which is the Borel sigma-algebra of the subspace `X`, the `𝔅(X)` of the question), and
  `f : X → ℝ` is measurable from it to the Borel sigma-algebra of `ℝ`.  This is the strongest
  natural reading of the hypothesis on `f` (a Borel measurable `f` is also measurable for the
  universally measurable sigma-algebra on `X`).
* `f(X)` is `Set.range f`.
-/

namespace OMA.S_mo_484931

open MeasureTheory

/-- A set of reals is universally measurable when it is measurable with respect to the completion
of every finite Borel measure on `ℝ`. -/
def UniversallyMeasurable (s : Set ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → NullMeasurableSet s μ

theorem main : ∀ X : Set ℝ, UniversallyMeasurable X →
    ∀ f : X → ℝ, Measurable f → UniversallyMeasurable (Set.range f) := by
  sorry

end OMA.S_mo_484931
