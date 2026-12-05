import Mathlib

/-!
# Stopping time sigma-fields

Source: https://mathoverflow.net/questions/220368
Credit: @artnoage

The question: let `(F_n)` be a discrete filtration and `S_n`, `S` (not necessarily finite)
stopping times with `S_n` increasing to `S`. Is it true that `F_{S_n}` increases to `F_S`, that is
`F_S = σ(⋃_n F_{S_n})`? The inclusion `σ(⋃ F_{S_n}) ≤ F_S` is the easy one (monotonicity
of `S ↦ F_S`); the delicate part is a set `A ∈ F_S` intersected with `{S = ∞}`.

Modelling choices.
* Filtration indexed by `ℕ`: `f : MeasureTheory.Filtration ℕ m`.
* Stopping times take values in `WithTop ℕ` (so `⊤` = infinity is allowed), as in Mathlib's
  `MeasureTheory.IsStoppingTime`.
* `F_S` is Mathlib's `MeasureTheory.IsStoppingTime.measurableSpace`. In the current Mathlib this is
  the textbook definition `F_S = {A ∈ F_∞ : A ∩ {S ≤ n} ∈ F_n for all n}` with
  `F_∞ = ⨆ n, F n = σ(⋃ F_n)`: its measurable sets are required to be `⨆ t, f t`-measurable.
  This requirement is essential and is what the asker uses (the open point is
  `A ∩ [S = ∞]`). Without it (defining `F_S` as all `A` with `A ∩ {S ≤ n} ∈ F_n`) the answer
  would be NO for a trivial reason: `S = ∞`, `S_n = n` gives `F_S` the whole ambient
  σ-algebra while `σ(⋃ F_{S_n}) = F_∞`. (Remark only; not formalised.)
* `σ(⋃_n F_{S_n})` is the supremum `⨆ n, F_{S_n}` of σ-algebras.
* The hypothesis that `S_n` increases to `S` is formalised as: for every `ω`, `n ↦ S_n ω` is monotone and `S ω = ⨆ n, S_n ω`
  (supremum in `WithTop ℕ`, equivalent to convergence in the order topology). `S` is
  assumed a stopping time (needed to even form `F_S`; it also follows from the other hypotheses).
-/

namespace OMA.S_mo_220368

theorem main :
    ∀ (Ω : Type) (m : MeasurableSpace Ω) (f : MeasureTheory.Filtration ℕ m)
      (S : ℕ → Ω → WithTop ℕ) (T : Ω → WithTop ℕ)
      (hS : ∀ n, MeasureTheory.IsStoppingTime f (S n))
      (hT : MeasureTheory.IsStoppingTime f T),
      (∀ ω, Monotone (fun n => S n ω)) →
      (∀ ω, T ω = ⨆ n, S n ω) →
      (⨆ n, (hS n).measurableSpace) = hT.measurableSpace := by
  sorry

end OMA.S_mo_220368
