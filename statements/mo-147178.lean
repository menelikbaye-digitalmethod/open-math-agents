import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Size of KL-divergence neighbourhoods

Source: https://mathoverflow.net/questions/147178

Consider the two Kullback-Leibler divergence neighbourhoods of a fixed
distribution `P'` at radius `α > 0`:
`P = {P : D_KL(P || P') < α}` and `Q = {Q : D_KL(P' || Q) < α}`.
What can be said about `|P|` and `|Q|`, and how does their comparison depend
on `P'`?

We formalize this on the 1-dimensional simplex `[0, 1]` of Bernoulli
distributions over `Bool` equipped with Lebesgue measure `volume` and
Mathlib's `InformationTheory.klDiv`. We prove that neither inequality holds
universally and that the ordering genuinely depends on `P'`, even among
strictly interior full-support distributions `p' ∈ (0, 1)`:
1. For the symmetric distribution `p' = 1 / 2` and every `α > 0`,
   `volume (Q_nbhd (1 / 2) α) < volume (P_nbhd (1 / 2) α)`.
2. There exist `p' ∈ (0, 1)` and `α > 0` for which the strict inequality
   reverses: `volume (P_nbhd p' α) < volume (Q_nbhd p' α)`.
-/

namespace OMA.S_mo_147178

open MeasureTheory InformationTheory

noncomputable def bernMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

noncomputable def P_nbhd (p' α : ℝ) : Set ℝ :=
  {p ∈ Set.Icc (0 : ℝ) 1 | klDiv (bernMeasure p) (bernMeasure p') < ENNReal.ofReal α}

noncomputable def Q_nbhd (p' α : ℝ) : Set ℝ :=
  {q ∈ Set.Icc (0 : ℝ) 1 | klDiv (bernMeasure p') (bernMeasure q) < ENNReal.ofReal α}

theorem main :
    (∀ α : ℝ, 0 < α → volume (Q_nbhd (1 / 2) α) < volume (P_nbhd (1 / 2) α)) ∧
      (∃ p' ∈ Set.Ioo (0 : ℝ) 1, ∃ α : ℝ, 0 < α ∧
        volume (P_nbhd p' α) < volume (Q_nbhd p' α)) := by
  sorry

end OMA.S_mo_147178
