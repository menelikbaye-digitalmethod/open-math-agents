import Mathlib

/-!
Source: https://mathoverflow.net/questions/302955
Credit: @joaonevess

For independent uniform observations on $[0,1]$, the question asks:

> Denote by $X^{(1)}\leq X^{(2)} \leq \cdots \leq X^{(n)}$ their order
> statistics, and write $\Delta^{(i)} = \vert X^{(i)} - EX^{(i)} \vert$
>
> I would like to show that :
> $$ \sup_{1 \leq i \leq n} \Delta^{(i)}
> \overset{\mathcal{P}}{\underset{n\to+\infty}{\longrightarrow}} 0 $$

A sample has length n + 1, so every positive length occurs. Rows are
independent within each row and have the common uniform law, given by
Lebesgue measure restricted to the unit interval. No independence or
consistency between different rows is required. A finite tuple is sorted
in ascending order, with repetitions retained, and integration over the
probability measure gives the expectation for each rank. The finite
supremum of the absolute deviations converges in probability in the
sense of TendstoInMeasure.

The top answer establishes the limit via fourth moments of beta order
statistics. The proof here uses the strong law for empirical distribution
functions on finite rational grids, then dominated convergence to center
each rank at its own expectation. Each sample row has the same law as
the corresponding initial segment of the product sample used in that
argument. The postscript suggests a nicer class of densities without
specifying a mathematical condition. No numerical source data are given.
-/

namespace OMA.S_mo_302955

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable def uniform01 : Measure ℝ := volume.restrict (Set.Icc 0 1)

noncomputable def orderStat {m : ℕ} (u : Fin m → ℝ) (i : Fin m) : ℝ :=
  u (Tuple.sort u i)

noncomputable def deviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ i : Fin m, |orderStat (fun j => X j ω) i -
    ∫ y, orderStat (fun j => X j y) i ∂μ|

universe u

theorem main :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ∀ n : ℕ, Fin (n + 1) → Ω → ℝ),
      (∀ n i, Measurable (X n i)) →
      (∀ n, iIndepFun (X n) μ) →
      (∀ n i, μ.map (X n i) = uniform01) →
      TendstoInMeasure μ (fun n => deviation μ (X n)) atTop (fun _ => (0 : ℝ)) := by
  sorry

end OMA.S_mo_302955
