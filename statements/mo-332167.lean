import Mathlib

/-!
# Discrepancy of the finite approximation of the Lebesgue measure

Source: https://mathoverflow.net/questions/332167
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `μ` be a probability measure on the closed unit square `Q = [0, 1]²` that is the average of
`N` Dirac measures at points of `Q`, and let `λ` be Lebesgue measure. The source defines `a(N)` as
the largest value such that every such `μ` admits a closed rectangle `R ⊆ Q`, with sides parallel
to the sides of `Q`, with `|μ(R) − λ(R)| ≥ a(N)`. In the comments the asker accepts the reading
`a(N) = inf_μ b(μ)` with `b(μ) = sup_R |μ(R) − λ(R)|`, and that is the definition used here. The
source asks for the rate of `a(N)` and guesses that `N · a(N)` tends to infinity, but slowly.

`main` states the order of growth of `a(N)`: there are constants `c > 0` and `C` such that
`c · log N / N ≤ a(N) ≤ C · log N / N` for every `N ≥ 2`. Both parts of the asker's guess follow
from it (`N · a(N) → ∞`, and only logarithmically fast). Not stated: the best constants, and the
analogous question in higher dimensions.

Conventions.
* A measure `μ` is given by points `x : Fin N → ℝ × ℝ` with every `x i ∈ Q`, repetitions allowed
  (the Dirac measures need not be at distinct points), and `μ(R) = #{i | x i ∈ R} / N`.
* Rectangles are `[a₁, b₁] × [a₂, b₂]` with `0 ≤ a₁ ≤ b₁ ≤ 1` and `0 ≤ a₂ ≤ b₂ ≤ 1`, and `λ(R)` is
  the Lebesgue measure `volume R` on `ℝ × ℝ`. Degenerate rectangles (segments and points) are
  included. They do not change `b(μ)`: shrinking closed rectangles around a point or segment
  eventually keep the same `μ`-mass while their Lebesgue measure tends to `0`.
* `b(μ)` and `a(N)` are written as `⨆` and `⨅` of families of reals in `[0, 1]`, so they are genuine
  suprema and infima. `log` is the natural logarithm, and `N ≥ 2` so that `log N > 0`.
-/

namespace OMA.S_mo_332167

open MeasureTheory

/-- The closed unit square `Q = [0, 1] × [0, 1]`. -/
def Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- `R` is a closed rectangle `[a₁, b₁] × [a₂, b₂]` contained in `Q`, with sides parallel to those
of `Q` (degenerate rectangles allowed). -/
def IsRect (R : Set (ℝ × ℝ)) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℝ, 0 ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ 1 ∧ 0 ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ 1 ∧
    R = Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂

/-- `μ(R)` for the average `μ` of the Dirac measures at `x 0, …, x (N - 1)`. -/
noncomputable def empMeas {N : ℕ} (x : Fin N → ℝ × ℝ) (R : Set (ℝ × ℝ)) : ℝ :=
  ({i | x i ∈ R}.ncard : ℝ) / N

/-- `b(μ) = sup_R |μ(R) − λ(R)|` over the closed rectangles `R ⊆ Q`. -/
noncomputable def b {N : ℕ} (x : Fin N → ℝ × ℝ) : ℝ :=
  ⨆ R : {R : Set (ℝ × ℝ) // IsRect R}, |empMeas x R.1 - (volume R.1).toReal|

/-- `a(N) = inf_μ b(μ)` over the averages `μ` of `N` Dirac measures at points of `Q`. -/
noncomputable def a (N : ℕ) : ℝ :=
  ⨅ x : {x : Fin N → ℝ × ℝ // ∀ i, x i ∈ Q}, b x.1

/-- The order of growth of `a(N)`: `c · log N / N ≤ a(N) ≤ C · log N / N` for all `N ≥ 2`. -/
theorem main : ∃ c C : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
    c * Real.log N / N ≤ a N ∧ a N ≤ C * Real.log N / N := by
  sorry

end OMA.S_mo_332167
