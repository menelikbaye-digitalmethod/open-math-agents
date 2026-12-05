import Mathlib

/-!
# Erdős Problem 177

Source: https://www.erdosproblems.com/177
Credit: @pcwebbjr

Find the smallest `h(d)` such that there is a function `f : ℕ → {-1, 1}` with, for every
`d ≥ 1`, `max_{P_d} |∑_{n ∈ P_d} f(n)| ≤ h(d)`, where `P_d` ranges over all finite arithmetic
progressions with common difference `d`.

Known results recorded on the source page: Cantor, Erdős, Schreiber and Straus showed that
`h(d) ≪ d!` is achievable; van der Waerden's theorem implies `h(d) → ∞`; Beck [Be17] showed that
`h(d) ≤ d^{8 + ε}` is achievable for every `ε > 0`; and Roth's discrepancy lower bound [Ro64]
implies `h(d) ≫ d^{1/2}`.

Formalization notes:

* `main` states the estimate as currently known, in the style of other open-ended Erdős
  statements in this collection: Beck's upper bound and the Roth lower bound. The `d!` bound and
  `h(d) → ∞` are implied by these two conjuncts and are not stated separately.
* `f : ℕ → ℤ` with `f n = 1 ∨ f n = -1` for every `n ≥ 1` (`IsSign f`). The value at `0` is never
  used, since progressions start at `a ≥ 1`, matching `f : ℕ → {-1, 1}` with `ℕ = {1, 2, …}`.
* A finite progression with common difference `d` is `{a, a + d, …, a + (L - 1) d}` with `a ≥ 1`
  and any length `L` (`L = 0` gives the empty sum). `DiscBound f d B` says every such sum has
  absolute value at most `B`.
* Since `h` is a function of `d` attached to a single `f`, the smallest `h(d)` is read through
  bounds that one `f` achieves for all `d` simultaneously. Beck's result: for every `ε > 0` there
  is one `f` and a constant `C` with `|∑_{P_d} f| ≤ C d^{8 + ε}` for every `d ≥ 1`.
* Lower bound. Roth's theorem says every `±1` colouring of `[1, N]` has an arithmetic progression
  in `[1, N]` with discrepancy `≥ c N^{1/4}`, and its proof only uses progressions with common
  difference at most about `√N`. Writing `M ≈ √N`, this gives the form stated here: there is
  `c > 0` such that for every admissible `f` and every `M ≥ 1`, some `d ≤ M` has a progression of
  difference `d` with sum exceeding `c √M`. This is the precise sense of `h(d) ≫ d^{1/2}`: no
  single `f` keeps `h(d) = o(d^{1/2})`, even as a running maximum over `d ≤ M`. Reviewers: this
  derivation is the step to check against [Ro64].
-/

namespace OMA.S_erdos_177

/-- `f` takes the values `1` and `-1` on the positive integers. -/
def IsSign (f : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1

/-- The sum of `f` over the progression `a, a + d, …, a + (L - 1) d`. -/
def APSum (f : ℕ → ℤ) (a d L : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, f (a + i * d)

/-- Every finite progression of common difference `d` starting at `a ≥ 1` has
`|∑ f| ≤ B`. -/
def DiscBound (f : ℕ → ℤ) (d : ℕ) (B : ℝ) : Prop :=
  ∀ a L : ℕ, 1 ≤ a → |(APSum f a d L : ℝ)| ≤ B

/-- Erdős Problem 177, the known estimates of `h(d)`: Beck's upper bound `d^{8 + ε}` and the
Roth lower bound `d^{1/2}`. -/
theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ f : ℕ → ℤ, IsSign f ∧ ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 1 ≤ d → DiscBound f d (C * (d : ℝ) ^ (8 + ε))) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ f : ℕ → ℤ, IsSign f → ∀ M : ℕ, 1 ≤ M →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧ ¬ DiscBound f d (c * Real.sqrt M)) := by
  sorry

end OMA.S_erdos_177
