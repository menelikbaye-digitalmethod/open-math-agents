import Mathlib

/-!
# Question regarding remark on geometric proof of strong maximal theorem

Source: https://mathoverflow.net/questions/488279
Credit: @lucataco

The question (asked by psychohistorian) is about Remark 1 of the paper of Córdoba and Fefferman,
A geometric proof of the strong maximal theorem: if `M` is of weak type (1,1) and `{R_k}` has the
disjointness property `P_1`, then `‖exp(∑ χ_{R_k})‖_1 ≤ C |⋃ R_k|` for some constant `C > 0`.
The asker wants to know why this remark is true. The paragraph headed Edit in the question
(added, according to the comments, by an_ordinary_mathematician) spells the claim out:

  Consider a collection of sets `B` in `[0,1]^2` whose union covers the whole square (they do not
  even have to be rectangles), and let `M` be the maximal function associated to this collection.
  If `R_1, ..., R_n` are sets from this collection, the P1 property asserts that
  `|R_j ∩ ⋃_{k=1}^{j-1} R_k| ≤ (1/2) |R_j|`. Now assume that `M` is of weak type (1,1). The claim
  is that there exist constants `c, C > 0` such that for any sequence `R_1, ..., R_n` which
  satisfies P1 it holds `‖exp(c ∑ χ_{R_k})‖_{L^1(⋃ R_k)} ≤ C |⋃ R_k|`.

Status on the page: there is one answer, by an_ordinary_mathematician (answer 503783, not
accepted). It derives the claim from a lemma on operators that are of weak type (1,1) and bounded
on `L^∞`, proved there with the Marcinkiewicz interpolation theorem, duality and the power series
of the exponential; the answer adds that a bounty is still offered for a solution that does not
use the series expansion. The Lean proof submitted with this statement is a different, direct
argument of ours: it applies the weak type inequality to indicator functions only and uses a
dyadic decomposition, with no interpolation, no duality and no series expansion.

What `main` states: exactly the claim of the Edit paragraph. For every collection `B` of
measurable sets in the plane whose union is the unit square and whose maximal function is of weak
type (1,1), there are real constants `c > 0` and `C > 0` such that for every `n` and every
sequence `R_0, ..., R_{n-1}` of members of `B` with the P1 property, the integral over `⋃ R_k` of
`exp(c ∑ χ_{R_k})` is at most `C |⋃ R_k|`. The constants are chosen before `n` and the sequence,
so they depend on `B` only.

Conventions and encoding.
* The ambient space is `ℝ × ℝ` with Lebesgue measure `volume`; `unitSquare` is
  `[0,1] × [0,1]`. The hypothesis `⋃₀ B = unitSquare` says both that the members of `B` lie in
  the square and that they cover it.
* The members of `B` are assumed measurable (`MeasurableSet`, the Borel sigma-algebra of the
  plane). The question does not say so in words, but it takes the measure `|R|` of these sets
  and integrates over them. Nothing else is assumed: they need not be rectangles and may have
  measure zero.
* `maximalFunction B f x` is `sup { (1/|R|) ∫_R |f| : R ∈ B, x ∈ R }`, with values in `[0, ∞]`.
  The average is Mathlib's `⨍⁻` (`laverage`): the integral of `|f|` over `R` divided by `|R|`,
  which is `0` when `|R| = 0`. The supremum over the empty family is `0`, so the maximal
  function vanishes off the square.
* `WeakType11 B`: there is a constant `A` (a nonnegative real) such that
  `t · |{x : M f (x) > t}| ≤ A · ‖f‖_1` for every Lebesgue integrable `f : ℝ × ℝ → ℝ` and every
  real `t ≥ 0`. Here `|·|` is `volume`, which for a set that is not measurable is its outer
  measure (the level set is a union of members of `B` and `B` may be uncountable), and `‖f‖_1`
  is written as the lower integral of `‖f x‖ₑ`.
* The sequence is indexed by `Fin n` (that is `0, ..., n-1` instead of `1, ..., n`), and the P1
  property reads `volume (R j ∩ ⋃ k < j, R k) ≤ (1/2) * volume (R j)` for every `j`.
* `∑ χ_{R_k}` is `∑ k, (R k).indicator (fun _ => 1) x`, a real number. The `L^1(⋃ R_k)` norm of
  the positive function `exp(c ∑ χ_{R_k})` is written as the lower Lebesgue integral over
  `⋃ k, R k` of `ENNReal.ofReal (Real.exp ...)`, and the right-hand side is
  `ENNReal.ofReal C * volume (⋃ k, R k)`; both sides are extended nonnegative reals.

Not stated here: the first display of the question (the remark as quoted from the paper, without
the constant `c` in the exponent and with the norm over the whole space, which, as the asker
observes, is infinite as written), and the request for an explanation of how the remark follows
from the linearization technique of the paper, which is not a mathematical statement.
-/

namespace OMA.S_mo_488279

open MeasureTheory

/-- The unit square `[0,1] × [0,1]` in the plane. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The maximal function associated with a collection `B` of sets:
`M f (x) = sup { (1/|R|) ∫_R |f| : R ∈ B, x ∈ R }`. -/
noncomputable def maximalFunction (B : Set (Set (ℝ × ℝ))) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ENNReal :=
  ⨆ R ∈ B, ⨆ (_ : x ∈ R), ⨍⁻ y in R, ‖f y‖ₑ ∂volume

/-- The maximal function of `B` is of weak type (1,1): there is a constant `A` with
`t · |{x : M f (x) > t}| ≤ A · ‖f‖₁` for every integrable `f` and every `t ≥ 0`. -/
def WeakType11 (B : Set (Set (ℝ × ℝ))) : Prop :=
  ∃ A : NNReal, ∀ f : ℝ × ℝ → ℝ, Integrable f → ∀ t : NNReal,
    (t : ENNReal) * volume {x | (t : ENNReal) < maximalFunction B f x} ≤ A * ∫⁻ x, ‖f x‖ₑ

theorem main :
    ∀ (B : Set (Set (ℝ × ℝ))),
      (∀ R ∈ B, MeasurableSet R) →
      ⋃₀ B = unitSquare →
      WeakType11 B →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R : Fin n → Set (ℝ × ℝ)),
        (∀ j, R j ∈ B) →
        (∀ j, volume (R j ∩ ⋃ k, ⋃ (_ : k < j), R k) ≤ (1 / 2) * volume (R j)) →
        ∫⁻ x in ⋃ k, R k,
            ENNReal.ofReal (Real.exp (c * ∑ k, (R k).indicator (fun _ => (1 : ℝ)) x))
          ≤ ENNReal.ofReal C * volume (⋃ k, R k) := by
  sorry

end OMA.S_mo_488279
