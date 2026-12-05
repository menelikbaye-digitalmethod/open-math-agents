import Mathlib

namespace OMA.S_mo_146323

open Filter MeasureTheory ProbabilityTheory

/-- The autoregressive predictor at time i, with lags 1 through r. -/
noncomputable def predictor {Ω : Type*} (r : ℕ) (α : ℕ → ℝ) (X : ℤ → Ω → ℝ)
    (i : ℤ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, α j * X (i - (j : ℤ)) ω

/-- The normalized sum in EQ1. -/
noncomputable def normalizedSum {Ω : Type*} (r : ℕ) (α : ℕ → ℝ)
    (X : ℤ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc 1 n, (X (i : ℤ) ω - predictor r α X (i : ℤ) ω) *
    X ((i : ℤ) - (k : ℤ)) ω) /
    Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))

/--
Paulo Angelo, Law of Iterated Logarithm for autoregressive process
https://mathoverflow.net/questions/146323

For each lag k from 1 through r of the given AR(r) process, does the
limsup in EQ1 almost surely equal a deterministic constant in (0, ∞)?

The opening definition of AR(r) gives positive order r, real coefficients
used at lags 1 through r, and the pointwise recursion with i.i.d. innovations.
We read it as a forward recursion from i = 1, the first index of EQ1.
The innovation ε n corresponds to ε at time n + 1. Integer indices
represent the prehistory X_(1-r), …, X_0. The displayed definition
leaves the prehistory and coefficients unrestricted. The i.i.d. N(0,1)
condition uses measurable innovations with joint independence and
Gaussian marginals of mean zero and variance one.

The question specifies k = 1..r, so c may depend on k and the process.
The almost-sure convention follows the asker's comment about strong
convergence. EQ1 uses natural logarithms, and the limsup is taken in
the extended reals as natural n tends to infinity. Lean totalizes the
expression at small n, which leaves the limsup unchanged.

Numerical controls used four innovations (1, -2, 3, 1). The normalized
residual sums at n = 4 agreed with direct innovation-times-lag sums
using hand-computed trajectories and the EQ1 denominator. With X_0 = 2,
the numerators were -3 and 35 for AR(1) coefficients 0 and 2.
For AR(2) with coefficients (1/2, -1/4) and (X_(-1), X_0) = (4, 2),
the numerators for lags 1 and 2 were -17/4 and 1.
-/
theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℕ) (α : ℕ → ℝ)
    (X : ℤ → Ω → ℝ) (ε : ℕ → Ω → ℝ),
    0 < r → (∀ i, Measurable (X i)) → (∀ n, Measurable (ε n)) →
    iIndepFun ε P → (∀ n, Measure.map (ε n) P = gaussianReal 0 1) →
    (∀ (n : ℕ) (ω : Ω),
      X ((n : ℤ) + 1) ω = predictor r α X ((n : ℤ) + 1) ω + ε n ω) →
    ∀ k ∈ Finset.Icc 1 r, ∃ c : ℝ, 0 < c ∧
      ∀ᵐ ω ∂P, limsup (fun n : ℕ => (normalizedSum r α X k n ω : EReal)) atTop = c := by
  sorry

end OMA.S_mo_146323

