import Mathlib

/-!
# Recursive differences of Cantor set

Source: https://mathoverflow.net/questions/430642 (AgnostMystic, 17 September 2022)
Credit: @sobrien032

“Is $E$ a set of zero or nonzero measure? Can it include some rational number?”

`main` states that the limiting set has positive Lebesgue measure and contains a rational number.

* `cantorSet` is Mathlib's middle-thirds Cantor set, built from the closed unit interval in ℝ.
* `stage 1` is the Cantor set. For each positive index, the next stage consists of
  absolute differences of distinct points of the current stage. The value at index zero
  is a placeholder and has no effect on the recurrence at positive indices or the limit.
* `limitSet` uses the pointwise limit of set membership. A real number belongs to the
  setwise lower limit when it belongs to every sufficiently late stage. The stages
  stabilize, so the setwise upper and lower limits agree. The limit of the closures
  also gives the same answers to the two questions.
* `MeasureTheory.volume` on ℝ is Lebesgue measure. Rational membership is expressed
  by casting a rational number into ℝ.
* The general invitation for observations, hints and insights is omitted because it
  specifies no further proposition.

Alessandro Della Corte's comment on the source points to the classical signed
Cantor difference identity, which gives both answers after iterating the stated rule.
-/

namespace OMA.S_mo_430642

/-- The absolute differences of distinct elements of a set of reals. -/
def unequalDistances (S : Set ℝ) : Set ℝ :=
  {t | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ |x - y| = t}

/-- The stages `E₁, E₂, …`, with an unused value at index zero. -/
noncomputable def stage : ℕ → Set ℝ
  | 0 => cantorSet
  | 1 => cantorSet
  | n + 2 => unequalDistances (stage (n + 1))

/-- The set of reals that belong to every sufficiently late stage. -/
noncomputable def limitSet : Set ℝ :=
  Filter.liminf stage Filter.atTop

/-- The limit has positive Lebesgue measure and contains a rational number. -/
theorem main : 0 < MeasureTheory.volume limitSet ∧ ∃ q : ℚ, (q : ℝ) ∈ limitSet := by
  sorry

end OMA.S_mo_430642
