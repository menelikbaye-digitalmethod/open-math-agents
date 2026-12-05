import Mathlib

/-!
# (Generalized) Uncentered Maximal Function $\tilde Mf$ in Stein's Harmonic Analysis

Source: https://mathoverflow.net/questions/401037
Credit: @pankajarm

What is stated: the asker cannot deduce the pointwise bound `M~f ≤ C · Mf` (uncentered maximal
function against the centered one) from the weaker engulfing assumption
`μ(B*(x,δ)) ≤ c₃ μ(B(x,δ))`, where `B*(x,δ)` is the union of all balls `B(y,δ)` meeting `B(x,δ)`,
and asks what is being missed. Nothing is missed: under that assumption alone the bound is false.
The statement gives a family of balls `B x δ` on the real line (with Lebesgue measure) such that
* every ball `B x δ` (`δ > 0`) is open and bounded,
* the family is monotone: `B x δ₁ ⊆ B x δ₂` for `δ₁ < δ₂`,
* the balls with centre `x` have union the whole line and intersection `{x}`,
* the weak assumption holds with a finite constant `c₃`,
and yet for every finite constant `C` there are a locally integrable `f` and a point `x` with
`C · Mf(x) < M~f(x)`.
Reading choices: dimension `n = 1` and `μ` = Lebesgue measure (the asker's setting is `ℝ^n` with a
Borel measure). `starBall B x δ` is the asker's `B*(x,δ)`; `avg B f y δ` is the average of `|f|` over
`B y δ`, computed in `ℝ≥0∞` as a lower Lebesgue integral divided by the measure of the ball;
`M` and `Mt` are the asker's `Mf` and `M~f` (suprema over `δ > 0`, resp. over all balls `B y δ`
containing `x`). The constant `C` is read as independent of `f` (as in the asker's own proof under
the stronger assumption), so the negation is: for each finite `C` some `f` and `x` violate it.
Asks left out: what exactly Stein's book intends by its remark is not addressed; only the
implication as the asker formulates it is refuted.
How it is settled: refuted by a concrete counterexample in the proof file: the usual intervals
`(x-δ, x+δ)` for `x ≠ 0` and the lopsided intervals `(-δ, min δ δ²)` for `x = 0`, with `c₃ = 6`
and `f` the indicator of a short interval `(0, ε)`, tested at `x = 0`.
-/

namespace OMA.S_mo_401037

open MeasureTheory ENNReal

/-- The asker's `B*(x,δ)`: the union of all balls `B(y,δ)` that meet `B(x,δ)`. -/
def starBall (B : ℝ → ℝ → Set ℝ) (x δ : ℝ) : Set ℝ :=
  ⋃ y ∈ {y : ℝ | (B x δ ∩ B y δ).Nonempty}, B y δ

/-- The average of `|f|` over the ball `B(y,δ)`. -/
noncomputable def avg (B : ℝ → ℝ → Set ℝ) (f : ℝ → ℝ) (y δ : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in B y δ, ‖f t‖ₑ) / volume (B y δ)

/-- The centered maximal function `Mf`. -/
noncomputable def M (B : ℝ → ℝ → Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), avg B f x δ

/-- The uncentered maximal function `M~f`. -/
noncomputable def Mt (B : ℝ → ℝ → Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (δ : ℝ) (_ : 0 < δ) (_ : x ∈ B y δ), avg B f y δ

theorem main : ∃ B : ℝ → ℝ → Set ℝ,
    (∀ x δ, 0 < δ → IsOpen (B x δ) ∧ Bornology.IsBounded (B x δ)) ∧
    (∀ x δ₁ δ₂, 0 < δ₁ → δ₁ < δ₂ → B x δ₁ ⊆ B x δ₂) ∧
    (∀ x, ⋃ δ ∈ Set.Ioi (0 : ℝ), B x δ = Set.univ) ∧
    (∀ x, ⋂ δ ∈ Set.Ioi (0 : ℝ), B x δ = {x}) ∧
    (∃ c₃ : ℝ≥0∞, c₃ ≠ ⊤ ∧ ∀ x δ, 0 < δ → volume (starBall B x δ) ≤ c₃ * volume (B x δ)) ∧
    ∀ C : ℝ≥0∞, C ≠ ⊤ →
      ∃ f : ℝ → ℝ, LocallyIntegrable f volume ∧ ∃ x, C * M B f x < Mt B f x := by sorry

end OMA.S_mo_401037
