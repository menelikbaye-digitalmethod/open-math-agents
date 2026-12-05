import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Source: https://arxiv.org/html/2406.08121v1#Thmconjecture4
Conjecture 4, assuming RH as in the paper. Zeros are counted with multiplicity.
-/
open scoped BigOperators Topology
open Filter

namespace OMA.S_arxiv_2406_08121

def IsZeta (Z : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => Complex.cpow ((n : ℂ) + 1) (-s)) (Z s)

def RH (Z : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, Z s = 0 → (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

noncomputable def derivativeOrderSum {k : ℕ} (n : Fin k → ℕ) : ℕ := ∑ i, n i

noncomputable def predictedMoment {k : ℕ} (n : Fin k → ℕ) (T : ℝ) : ℂ :=
  let d := derivativeOrderSum n
  (-1 : ℂ) ^ (d + k) *
    (∏ i : Fin k, ((n i).factorial : ℂ)) / ((d + 1).factorial : ℂ) *
    (Real.log (T / (2 * Real.pi)) : ℂ) ^ d

noncomputable def meanMoment {k : ℕ} (Z : ℂ → ℂ) (n : Fin k → ℕ)
    (S : Finset ℂ) : ℂ :=
  (∑ z ∈ S, ((analyticOrderAt Z z).toNat : ℂ) *
    ∏ i : Fin k, iteratedDeriv (n i) Z z) /
  (∑ z ∈ S, ((analyticOrderAt Z z).toNat : ℂ))

theorem main :
    ∀ Z : ℂ → ℂ, IsZeta Z → RH Z →
      ∀ (k : ℕ) (n : Fin k → ℕ), 0 < k → (∀ i, 0 < n i) →
        ∃ zeros : ℝ → Finset ℂ,
          (∀ T z, z ∈ zeros T ↔ Z z = 0 ∧ 0 < z.im ∧ z.im ≤ T) ∧
          Tendsto (fun T : ℝ => meanMoment Z n (zeros T) / predictedMoment n T)
            atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2406_08121
