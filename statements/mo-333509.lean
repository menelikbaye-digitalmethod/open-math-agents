import Mathlib

/-!
# Concerning Luzin-(N)-property

Source: https://mathoverflow.net/questions/333509
Credit: @ssepic

Definition (from the post): a function `f : ℝ → ℝ` has the Luzin (N) property if `f` maps
every null set to a null set. For measurable `f` with this property, `f⁻¹(x)` is countable for
almost every `x`. The question: "Is there a function `f` having Luzin-(N)-property and a
nonnull set `A` so that for any `x ∈ A`, `f⁻¹(x)` is uncountable?" The post notes a positive
answer under extra set-theoretic assumptions and asks for an answer within ZFC; `f` is not
required to be measurable.

Formalization notes:
* "Null" is Lebesgue (outer) measure zero: `volume s = 0`. `volume` is an outer measure on all
  subsets of `ℝ`, so this applies to arbitrary sets, as the definition requires.
* "Nonnull set `A`" is `volume A ≠ 0`; `A` is not required to be measurable.
* `f⁻¹(x)` is `f ⁻¹' {x}`; uncountable is `¬ (f ⁻¹' {x}).Countable`.
* The statement is the affirmative answer, as a plain existence statement (no extra axioms).
-/

namespace OMA.S_mo_333509

open MeasureTheory

/-- `f` has the Luzin (N) property: it maps Lebesgue null sets to Lebesgue null sets. -/
def LuzinN (f : ℝ → ℝ) : Prop :=
  ∀ s : Set ℝ, volume s = 0 → volume (f '' s) = 0

/-- Some `f : ℝ → ℝ` with the Luzin (N) property has uncountable fibres over every point of a
set of positive outer measure. -/
theorem main :
    ∃ f : ℝ → ℝ, LuzinN f ∧
      ∃ A : Set ℝ, volume A ≠ 0 ∧ ∀ x ∈ A, ¬ (f ⁻¹' {x}).Countable := by
  sorry

end OMA.S_mo_333509
