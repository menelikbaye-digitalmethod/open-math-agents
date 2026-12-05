import Mathlib

/-!
# No distribution-free nonnegative unbiased estimator of the exponential mean

Source: https://mathoverflow.net/questions/100254

An estimator observes independent samples and stops after a finite prefix, possibly using
independent internal randomness. For each list of samples, record the expected output times
the indicator of stopping at that list, averaged over the internal randomness. These
contributions are nonnegative if the estimator is positive almost surely. Their expected
sum under the sampling law would have to equal the exponential of the mean.

We rule this out already for the unbounded-below laws supported on the nonpositive integers.
The index n represents the observation −n.
-/

namespace OMA.S_mo_100254

def UnboundedLaw (p : ℕ → ℝ) (μ : ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧ HasSum (fun n : ℕ => -(n : ℝ) * p n) μ ∧
    ∀ N, ∃ n ≥ N, 0 < p n

noncomputable def likelihood (p : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map p).prod

theorem main :
    ¬ ∃ contribution : List ℕ → ℝ, (∀ w, 0 ≤ contribution w) ∧
      ∀ (p : ℕ → ℝ) (μ : ℝ), UnboundedLaw p μ →
        HasSum (fun w => contribution w * likelihood p w) (Real.exp μ) := by
  sorry

end OMA.S_mo_100254
