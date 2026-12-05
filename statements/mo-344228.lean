import Mathlib

/-!
Source: https://mathoverflow.net/questions/344228
Credit: @joaonevess

> Let $S_n = \sum_{i=1}^n X_i$ where $X_i \in \mathbb R^d$ are iid. random
> vectors with $E[X_i]=0$.
> In my work, we are just looking to show that for some $k\sim\log m$, we get
> at least polynomial probability, that is
> $\Pr[\forall_{n=1}^m S_n \le k]\ge 1/m^d$.

The increment law on real $d$-vectors is arbitrary with integrable centered
coordinates. The finite product law gives independent identically distributed
increments. The partial sum uses the first $n$ increments and the comparison
is coordinatewise. The logarithmic scale is expressed by eventual existence
of positive thresholds bounded by a common constant times $\log m$. Since
increasing thresholds only increases the probability, one can equivalently
take every threshold equal to that constant times $\log m$.

The posted answer points to cone survival results. The accompanying
counterexample settles the proposed bound in the stated generality. It uses
the anti-diagonal direction discussed in the question, with increments
$(Y,-Y)$ where $Y$ takes an independent fair sign times $J^2$ and
$\Pr[J=j]=2^{-j-1}$. This centered law has finite second moments.
At times $m=4^j$, surviving with logarithmic thresholds rules out every
positive jump of size $j^2$, for all sufficiently large $j$. The resulting
upper bound on the survival probability is smaller than $1/m^2$.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_344228

def position {d m : ℕ} (x : Fin m → Fin d → ℝ) (s : ℕ) (j : Fin d) : ℝ :=
  ∑ i : Fin m with i.val < s, x i j

def stays {d m : ℕ} (k : Fin d → ℝ) : Set (Fin m → Fin d → ℝ) :=
  {x | ∀ s : ℕ, 0 < s → s ≤ m → ∀ j : Fin d, position x s j ≤ k j}

theorem main :
    ∀ d : ℕ, 0 < d → ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ →
      (∀ j : Fin d, Integrable (fun x => x j) μ ∧ (∫ x, x j ∂μ) = 0) →
      ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ m : ℕ, 1 < m → M ≤ m →
        ∃ k : Fin d → ℝ, (∀ j, 0 < k j ∧ k j ≤ C * Real.log (m : ℝ)) ∧
          1 / (m : ℝ) ^ d ≤ (Measure.pi (fun _ : Fin m => μ)).real (stays k) := by
  sorry

end OMA.S_mo_344228
