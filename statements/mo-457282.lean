import Mathlib

/-!
# finite dimensionality of a subspace of a Banach space

Source: https://mathoverflow.net/questions/457282
Credit: @joaonevess

The question. Let `H` be the space of measurable functions on `(0,1)` such that
`‖u‖²_H = ∫₀¹ x² |∂ₓu|² dx + ∫₀¹ |u|² dx < ∞`. Let `C > 0` be a constant. Suppose that `W ⊂ H`
is a subspace such that for all `u ∈ H` there holds `∫₀¹ x² |∂ₓu|² dx ≤ C ∫₀¹ |u|² dx`. Let
`δ ∈ (0,1)`. Is it true that the restriction set `W|_(δ,1) := {u|_(δ,1) : u ∈ W}` is a finite
dimensional subspace?

The thread has no answer. The answer is no, and the disproof gives a counterexample: an
infinite family of smooth functions with pairwise disjoint supports, each made of a bump inside
`(δ,1)` plus a large multiple of a bump near `0`. The weight `x²` makes the ratio
`∫ x² |u'|² / ∫ |u|²` invariant under the dilation `u(x) ↦ u(x/ρ)`, so the bumps near `0` all
have the same ratio; scaling each one up makes every member satisfy the inequality, disjoint
supports give it to every linear combination, and the parts inside `(δ,1)` are linearly
independent.

How it is read.
* Functions are real valued, defined on `ℝ`; only their values on `(0,1)` matter.
* `∂ₓu` is the weak derivative on `(0,1)`: `IsWeakDeriv u v` says `∫₀¹ u φ' = -∫₀¹ v φ` for every
  `C^∞` function `φ` with compact support inside `(0,1)`.
* `u ∈ H` with weak derivative `v` (`InH u v`): `u` and `v` are locally integrable on `(0,1)`,
  `v` is a weak derivative of `u`, and `x² v²` and `u²` are integrable on `(0,1)` (the two
  integrals in `‖u‖_H` are finite).
* The source writes for all `u ∈ H` in the hypothesis on `W`; that is a slip (no subspace is
  involved then, and the inequality fails on `H`), so it is read as for all `u ∈ W`. A weak
  derivative is unique almost everywhere, so asking the inequality for one weak derivative `v`
  of `u` (as `main` does) is the same as asking it for every one.
* `W` is any linear subspace of `H` (`Submodule ℝ (ℝ → ℝ)` all of whose members lie in `H`).
* Elements of `H` are functions up to equality almost everywhere, so `W|_(δ,1)` is finite
  dimensional exactly when for some `N` any `N + 1` members of `W` have a nontrivial linear
  combination that vanishes almost everywhere on `(δ,1)`. That is the conclusion of `main`.
* `C > 0` and `δ ∈ (0,1)` are arbitrary, as in the question, so `main` quantifies over them.

Data check: none applies (no numeric data in the thread).
-/

namespace OMA.S_mo_457282

open MeasureTheory Set
open scoped ContDiff

/-- `v` is a weak derivative of `u` on `(0,1)`: `∫₀¹ u φ' = -∫₀¹ v φ` for every smooth `φ` with
compact support inside `(0,1)`. -/
def IsWeakDeriv (u v : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) 1 →
    ∫ x in Ioo (0 : ℝ) 1, u x * deriv φ x = -∫ x in Ioo (0 : ℝ) 1, v x * φ x

/-- `u` belongs to `H`, with weak derivative `v`: both are locally integrable on `(0,1)` and
`∫₀¹ x² v² < ∞`, `∫₀¹ u² < ∞`. -/
def InH (u v : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn u (Ioo (0 : ℝ) 1) ∧ LocallyIntegrableOn v (Ioo (0 : ℝ) 1) ∧
    IsWeakDeriv u v ∧ IntegrableOn (fun x => x ^ 2 * v x ^ 2) (Ioo (0 : ℝ) 1) ∧
    IntegrableOn (fun x => u x ^ 2) (Ioo (0 : ℝ) 1)

theorem main :
    ∀ C : ℝ, 0 < C → ∀ W : Submodule ℝ (ℝ → ℝ),
      (∀ u ∈ W, ∃ v, InH u v ∧
        ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * v x ^ 2 ≤ C * ∫ x in Ioo (0 : ℝ) 1, u x ^ 2) →
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ N : ℕ, ∀ f : Fin (N + 1) → ℝ → ℝ, (∀ i, f i ∈ W) →
        ∃ c : Fin (N + 1) → ℝ, c ≠ 0 ∧
          ∀ᵐ x ∂(volume.restrict (Ioo δ 1)), ∑ i, c i * f i x = 0 := by
  sorry

end OMA.S_mo_457282
