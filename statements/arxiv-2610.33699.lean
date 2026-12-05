import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bernoulli

/-!
# Convergence of the scaled fractional Stirling remainder degree

Source: https://arxiv.org/abs/2610.33699v1 (Valmir Krasniqi, Section 6, second open question)
Credit: @OriRune

This is the positive answer to the convergence question for each fixed derivative order.
It does not conjecture a specific value for the limit.
-/

namespace OMA.S_arxiv_2610_33699

open Filter Set
open scoped ContDiff

/-- Complete monotonicity of a function on the positive real axis. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧
    ∀ (j : ℕ) (x : ℝ), 0 < x → 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j f x

noncomputable def degreeCM (f : ℝ → ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 ≤ ρ ∧ CompletelyMonotone (fun x => x ^ ρ * f x)}

noncomputable def remainder (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n *
    (Real.log (Real.Gamma x) - (x - 1 / 2) * Real.log x + x - (1 / 2) * Real.log (2 * Real.pi) -
      ∑ k ∈ Finset.Icc 1 n,
        (bernoulli (2 * k) : ℝ) / (2 * (k : ℝ) * (2 * (k : ℝ) - 1) * x ^ (2 * k - 1)))

noncomputable def fractionalExcess (n m : ℕ) : ℝ :=
  degreeCM (fun x => (-1 : ℝ) ^ m * iteratedDeriv m (remainder n) x) -
    (2 * (n : ℝ) + (m : ℝ) - 2)

theorem main :
    ∀ m : ℕ, ∃ L : ℝ,
      Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) * fractionalExcess n m)
        atTop (nhds L) := by
  sorry

end OMA.S_arxiv_2610_33699
