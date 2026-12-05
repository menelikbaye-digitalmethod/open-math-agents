import Mathlib

/-!
# Must the rows of a transition matrix be distinct?

Source: https://mathoverflow.net/questions/233369
Credit: @petepp2

For a continuous-time Markov chain on a countable state space `S`, with transition matrices
`P_t`, is it true that for every `t ≥ 0` all rows of `P_t` are distinct? This holds for finite
`S` and for bounded generators; the question is open in general.

We model the chain by a standard (honest) transition function: nonnegative stochastic matrices
`P_t` (`t ≥ 0`) with `P_0 = I`, the Chapman–Kolmogorov equations, and `P_t(i,i) → 1` as `t → 0⁺`.
We state the positive answer.
-/

namespace OMA.S_mo_233369

open Filter Topology

open Classical in
/-- `P` is a standard stochastic transition function on the state space `S`. -/
structure IsTransitionFunction {S : Type} (P : ℝ → S → S → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → ∀ i j, 0 ≤ P t i j
  summable : ∀ t, 0 ≤ t → ∀ i, Summable (P t i)
  stochastic : ∀ t, 0 ≤ t → ∀ i, ∑' j, P t i j = 1
  initial : ∀ i j, P 0 i j = if i = j then 1 else 0
  chapman_kolmogorov : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ i j, P (s + t) i j = ∑' k, P s i k * P t k j
  standard : ∀ i, Tendsto (fun t => P t i i) (𝓝[>] 0) (𝓝 1)

/-- MathOverflow 233369: the rows of every transition matrix `P_t` are pairwise distinct. -/
theorem main : ∀ (S : Type) [Countable S] (P : ℝ → S → S → ℝ), IsTransitionFunction P →
    ∀ t, 0 ≤ t → ∀ i j : S, i ≠ j → P t i ≠ P t j := by
  sorry

end OMA.S_mo_233369
