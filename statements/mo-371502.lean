import Mathlib

/-!
# A selection principle in measure theory

Source: https://mathoverflow.net/questions/371502 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question. A Borel subset `B` of the unit interval `I = (0, 1)` is a density neighborhood of a
set `A ⊆ I` if for every `a ∈ A`,
`lim_(ε -> 0) λ(B ∩ [a - ε, a + ε]) / (2 ε) = 1`, where `λ` is Lebesgue measure. Problem: let
`A ⊆ I` be a set of Lebesgue measure zero and `(B_n)` a sequence of Borel density neighborhoods of
`A`. Is there a sequence of compact sets `(K_n)` such that `K_n ⊆ B_n` for all `n` and the set
`K = ⋃ K_n` is a density neighborhood of `A`?

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* Sets are subsets of `ℝ` contained in `Set.Ioo 0 1`; `λ` is `MeasureTheory.volume` on `ℝ`. For
  `a` in `(0, 1)` and small `ε` the interval `[a - ε, a + ε]` lies in `(0, 1)`, so working in `ℝ`
  changes nothing.
* The limit is taken as `ε` tends to 0 through positive values.
* Borel is `MeasurableSet` for the Borel sigma-algebra of `ℝ`. The union `K` of compact sets is
  Borel, so asking that it be a density neighborhood is meaningful; the definition below includes
  measurability.
* `A` has Lebesgue measure zero in the sense of outer measure (`volume A = 0`); `A` itself is not
  assumed Borel.
-/

namespace OMA.S_mo_371502

open MeasureTheory Filter Topology

/-- `B` is a Borel subset of `(0, 1)` with Lebesgue density 1 at every point of `A`. -/
def IsDensityNhd (B A : Set ℝ) : Prop :=
  MeasurableSet B ∧ B ⊆ Set.Ioo 0 1 ∧ ∀ a ∈ A,
    Tendsto (fun ε : ℝ => (volume (B ∩ Set.Icc (a - ε) (a + ε))).toReal / (2 * ε))
      (𝓝[>] 0) (𝓝 1)

/-- For a null set `A ⊆ (0, 1)` and Borel density neighborhoods `B n` of `A`, there are compact
`K n ⊆ B n` whose union is a density neighborhood of `A`. -/
theorem main : ∀ (A : Set ℝ) (B : ℕ → Set ℝ), A ⊆ Set.Ioo 0 1 → volume A = 0 →
    (∀ n, IsDensityNhd (B n) A) →
    ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ K n ⊆ B n) ∧ IsDensityNhd (⋃ n, K n) A := by
  sorry

end OMA.S_mo_371502
