import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Time from the first customer to first detection

Source: https://mathoverflow.net/questions/153690

This addresses the question about the distribution of the duration of stage 2.
Start with k >= 1 undetected customers, with k = 1 giving the stage in the post.
The next arrival has an exponential clock at rate arrival, and each customer
has an independent exponential detection clock at rate detection. Complaints
have no effect on either clock. Until detection, every jump is a new arrival.

The joint transform is the Laplace transform of time until detection, weighted
by the indicator that exactly m more customers arrive first. Its race integral
uses the density of the winning clock times the survival of its competitor.
After an arrival, memorylessness lets the model use fresh clocks at the next
queue size. At Laplace parameter zero these joint transforms are probabilities.
-/

namespace OMA.S_mo_153690

open MeasureTheory

noncomputable def raceMoment (winning other s : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0,
    winning * Real.exp (-(winning * t)) * Real.exp (-(other * t)) * Real.exp (-(s * t))

noncomputable def jointMoment (arrival detection s : ℝ) : ℕ → ℕ → ℝ
  | 0, k => raceMoment ((k : ℝ) * detection) arrival s
  | m + 1, k =>
      raceMoment arrival ((k : ℝ) * detection) s *
        jointMoment arrival detection s m (k + 1)

theorem main : ∀ (arrival detection : ℝ) (k : ℕ),
    0 ≤ arrival → 0 < detection → 0 < k →
    (∀ (s : ℝ) (m : ℕ), 0 ≤ s →
      jointMoment arrival detection s m k =
        (∏ i ∈ Finset.range m, arrival / (arrival + ((k + i : ℕ) : ℝ) * detection + s)) *
        (((k + m : ℕ) : ℝ) * detection /
          (arrival + ((k + m : ℕ) : ℝ) * detection + s))) ∧
    Filter.Tendsto
      (fun n => ∑ m ∈ Finset.range n, jointMoment arrival detection 0 m k)
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_153690
