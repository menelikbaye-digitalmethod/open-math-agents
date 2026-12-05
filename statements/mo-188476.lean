import Mathlib

/-!
# Two questions about universally measurable sets

Source: https://mathoverflow.net/questions/188476
Credit: @AlexeySamosadov

The question asks, in ZFC:

(1) Is there a universally measurable set of reals which does not have the Baire property?
(2) Is there a universally measurable set of reals which is not universally Baire?

and recalls the definitions: a set of reals `A` is universally measurable if for every Borel
(probability) measure `m` on the reals, `A` equals some Borel set modulo an `m`-null set; `A` is
universally Baire if for every topological space `X` and continuous function `f : X → ℝ` the
preimage `f⁻¹[A]` has the Baire property in `X` (equals an open set modulo meager).

Reading choices:
* The three definitions below are the ones recalled in the question. `symmDiff` is the symmetric
  difference, `MeasurableSet` on `ℝ` is the Borel σ-algebra, and `m S = 0` for a possibly
  non-measurable `S` means that `S` is contained in a Borel `m`-null set.
* `universally Baire` quantifies over all topological spaces, as in the question. Other authors use
  other classes of domains (compact, Polish, compact metrizable). Elekes and Pálfy
  (arXiv:2610.36265) show that these choices need not give the same notion, so the domain is kept
  exactly as the question has it.
* Topological spaces range over `Type`, the universe of `ℝ`.
* Both questions are stated, for the answer yes. The first conjunct implies the second (take
  `X = ℝ` and `f = id`), so `main` is equivalent to a positive answer to (1).

Status: the question whether it is consistent that every universally measurable set has the Baire
property goes back to Mauldin, Preiss and von Weizsäcker (Ann. Probab. 11 (1983), 970-988). Larson
and Shelah (Universally measurable sets may all be Delta^1_2, Fund. Math. 266 (2024)) say that it
is still open, and Elekes and Pálfy (November 2026) call it a famous open problem. As the question
notes, a Luzin set (which exists under the Continuum Hypothesis) is a positive example for (1), so
a positive answer is consistent; what is asked for is an example without extra hypotheses.
-/

namespace OMA.S_mo_188476

open MeasureTheory

/-- `A` is universally measurable: for every Borel probability measure `m` on the reals, `A` equals
some Borel set modulo an `m`-null set. -/
def UniversallyMeasurable (A : Set ℝ) : Prop :=
  ∀ m : Measure ℝ, IsProbabilityMeasure m →
    ∃ B : Set ℝ, MeasurableSet B ∧ m (symmDiff A B) = 0

/-- `S` has the Baire property in `X`: it equals an open set modulo a meager set. -/
def HasBaireProperty {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ IsMeagre (symmDiff S U)

/-- `A` is universally Baire: for every topological space `X` and continuous `f : X → ℝ`, the
preimage of `A` under `f` has the Baire property in `X`. -/
def UniversallyBaire (A : Set ℝ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (f : X → ℝ), Continuous f → HasBaireProperty (f ⁻¹' A)

/-- Questions (1) and (2) of the source. -/
theorem main :
    (∃ A : Set ℝ, UniversallyMeasurable A ∧ ¬ HasBaireProperty A) ∧
    (∃ A : Set ℝ, UniversallyMeasurable A ∧ ¬ UniversallyBaire A) := by
  sorry

end OMA.S_mo_188476
