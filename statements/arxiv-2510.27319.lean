import Mathlib

/-!
# Scoped pull-count bound for a non-top arm

Emmanuel Pilliat, *Adaptive Algorithms for Infinitely Many-Armed Bandits:
A Unified Framework*, Appendix A.2, Step 3, inequality (21).
https://arxiv.org/abs/2510.27319

For a non-top arm, the quantile gap from (17) and the upper confidence
bound comparison at its pulls in the exploration scope bound the number
of those pulls. The comparison records (19) and (20) on the event where
the confidence bounds hold. The quantile gap is positive where the
inverse squared gap in (21) is defined. Time steps are zero indexed.
-/

namespace OMA.S_arxiv_2510_27319

def priorPulls (play : ℕ → ℕ) (arm step : ℕ) : ℕ :=
  ((Finset.range step).filter (fun s => play s = arm)).card

def scopedPulls (play : ℕ → ℕ) (arm t : ℕ) (scope : Finset ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun s => s ∈ scope ∧ play s = arm)

theorem main : ∀ (play : ℕ → ℕ) (arm t : ℕ) (scope : Finset ℕ)
    (β ζ ψ ρ ν qρ qν : ℝ),
    1 / 4 ≤ β → 0 ≤ ζ → 1 ≤ ψ → ψ ≤ ρ * t → ρ < ν → ν ≤ 1 → qν < qρ →
    qν + ζ * Real.sqrt (ν * ψ / (ρ * t)) ≤ qρ →
    (∀ s ∈ scopedPulls play arm t scope, 0 < priorPulls play arm s →
      qρ ≤ qν + 2 * Real.sqrt (ζ ^ 2 * β / priorPulls play arm s)) →
    ((scopedPulls play arm t scope).card : ℝ) ≤ 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 + 1 ∧
    ((scopedPulls play arm t scope).card : ℝ) ≤ 4 * β * (ρ * t) / (ψ * ν) + 1 ∧
    ((scopedPulls play arm t scope).card : ℝ) ≤ 8 * β * (ρ * t) / (ψ * ν) := by
  sorry

end OMA.S_arxiv_2510_27319
