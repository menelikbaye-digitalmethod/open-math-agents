import Mathlib

/-! # Error term for Euler-Maclaurin summation formula when applied to infinitely smooth functions?
Source: https://mathoverflow.net/questions/226765
-/
namespace OMA.S_mo_226765
open Filter MeasureTheory Topology

/-- Counterexample: even on the unit interval the error after adding the endpoint corrections need not tend to zero. Over the whole line the sum and integral can also differ. -/
theorem main : ∃ f : ℝ → ℝ → ℝ,
    (∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun z => f z x)) ∧
    (∀ m : ℕ, ∃ g : ℝ, ∀ x z, |iteratedDeriv m (fun t => f t x) z| ≤ g) ∧
    (∀ (m : ℕ) x, Tendsto (fun z => |iteratedDeriv m (fun t => f t x) z|) atTop (𝓝 0) ∧
      Tendsto (fun z => |iteratedDeriv m (fun t => f t x) z|) atBot (𝓝 0)) ∧
    (∀ x, Summable (fun n : ℤ => f n x)) ∧
    (∀ x, Tendsto (fun T : ℝ => ∫ z in -T..T, f z x) atTop (𝓝 (∫ z, f z x))) ∧
    ∀ x, (∑' n : ℤ, f n x) ≠ (∫ z, f z x) ∧
      ¬ Tendsto (fun m : ℕ => (∫ z in (0:ℝ)..1, f z x) + (f 0 x + f 1 x)/2 +
        ∑ k ∈ Finset.range m, (bernoulli (2*k+2) : ℝ) / (Nat.factorial (2*k+2) : ℝ) *
          (iteratedDeriv (2*k+1) (fun t => f t x) 1 - iteratedDeriv (2*k+1) (fun t => f t x) 0))
        atTop (𝓝 (f 0 x + f 1 x)) := by sorry
end OMA.S_mo_226765
