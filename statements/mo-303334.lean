import Mathlib

/-!
# Covering inequality for sets of intervals

Source: https://mathoverflow.net/questions/303334
Credit: @JeremyDevs

Question (MathOverflow 303334). Let `I` and `J` be finite sets of open intervals `(a,b) ⊂ ℝ`. For
a finite set of points `P ⊂ ℝ` denote by `I_P, J_P` the subsets of intervals from `I` and `J`
containing some point from `P`. Suppose that `|I_P| ≤ |J_P| + 1` for all finite subsets `P`, and
that equality is achieved for at least one finite `P`. Must there exist some interval
`(a,b) ∈ I` which contains at least one point from each set `P` for which equality is achieved?

`main` states that the answer is yes.

Conventions:
* An open interval `(a,b)` with `a < b` is encoded by the pair `(a, b) : ℝ × ℝ`; `I` and `J` are
  finite sets of such pairs.
* `hits P ab` says that the interval encoded by `ab` contains a point of `P`, and
  `count K P = |K_P|` is the number of intervals of `K` containing a point of `P`.
-/

namespace OMA.S_mo_303334

/-- The open interval encoded by `ab` contains a point of `P`. -/
abbrev hits (P : Finset ℝ) (ab : ℝ × ℝ) : Prop := ∃ p ∈ P, ab.1 < p ∧ p < ab.2

/-- `count K P = |K_P|`, the number of intervals of `K` containing some point of `P`. -/
noncomputable def count (K : Finset (ℝ × ℝ)) (P : Finset ℝ) : ℕ := by
  classical
  exact (K.filter (hits P)).card

/-- If `|I_P| ≤ |J_P| + 1` for all finite `P`, with equality for some `P`, then some interval of
`I` meets every finite `P` attaining equality. -/
theorem main : ∀ I J : Finset (ℝ × ℝ), (∀ ab ∈ I ∪ J, ab.1 < ab.2) →
    (∀ P : Finset ℝ, count I P ≤ count J P + 1) →
    (∃ P : Finset ℝ, count I P = count J P + 1) →
    ∃ ab ∈ I, ∀ P : Finset ℝ, count I P = count J P + 1 → hits P ab := by
  sorry

end OMA.S_mo_303334
