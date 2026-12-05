import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Can a superadditive set function be upper-bounded by a measure?

Source: https://mathoverflow.net/questions/335229

Credit: @yhay81

Let `Q` be a probability measure on a Euclidean space `E` and put `f(K) = -log(1 - Q(K))` for
compact `K`. The question asks whether there is a locally finite measure `Λ` on `E` with
`Λ(K) ≥ f(K)` for every compact `K`. In the comments the asker adds that `Q` has full support,
and the answer constructs such a `Λ` under the weaker assumption `Q(K) < 1` for every compact `K`
(which full support implies, and without which `f` takes the value `+∞`).

Here `E = EuclideanSpace ℝ (Fin d)` with its Borel structure, and the statement is the answer's
claim: if `Q(K) < 1` for all compact `K`, such a locally finite `Λ` exists. The value `f(K)` is a
nonnegative real and is compared with `Λ(K)` in `ℝ≥0∞` through `ENNReal.ofReal`.
-/

namespace OMA.S_mo_335229

open MeasureTheory

theorem main :
    ∀ (d : ℕ) (Q : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure Q →
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → Q K < 1) →
      ∃ Λ : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure Λ ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          ENNReal.ofReal (-Real.log (1 - (Q K).toReal)) ≤ Λ K := by
  sorry

end OMA.S_mo_335229
