import Mathlib

/-!
# Iteratively (approximately) solving a sum of exponentials

Source: https://mathoverflow.net/questions/128672

Given a constant `C` and a stream of observations `x₀, x₁, …`, we wish to iteratively solve
`C = ∑_{i < n} x_i * exp(x_i / T)` for `T > 0` using only a fixed-size recursive state updated
per observation (independent of `n`). Fixing any finite strictly increasing grid of positive
temperatures `0 < T₀ < T₁ < … < T_{m+1}`, maintaining the partial sums at each grid point
requires `O(1)` work per observation (independent of `n`), tracks the exact sum on the grid,
certifies an adjacent bracketing interval containing an exact root (unique whenever some
`x_i ≠ 0`) with midpoint error at most half the interval width, and certifies out-of-range
targets when `C` lies outside the grid's range.
-/

namespace OMA.S_mo_128672

/-- Apply a streaming update rule `update` starting from `init` across observations
`x 0, ..., x (n - 1)`. -/
def streamState {α : Type*} (init : α) (update : α → ℝ → α) (x : ℕ → ℝ) : ℕ → α
  | 0 => init
  | n + 1 => update (streamState init update x n) (x n)

theorem main :
    ∀ (m : ℕ) (grid : Fin (m + 2) → ℝ),
      (∀ k, 0 < grid k) → StrictMono grid →
      ∃ (init : Fin (m + 2) → ℝ) (update : (Fin (m + 2) → ℝ) → ℝ → (Fin (m + 2) → ℝ)),
        ∀ (x : ℕ → ℝ) (n : ℕ) (C : ℝ),
          let state := streamState init update x n
          (∀ k, state k = ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid k)) ∧
          (state (Fin.last (m + 1)) ≤ C ∧ C ≤ state 0 →
            ∃ j : Fin (m + 1),
              state j.succ ≤ C ∧ C ≤ state j.castSucc ∧
              ∃ T ∈ Set.Icc (grid j.castSucc) (grid j.succ),
                (∑ i ∈ Finset.range n, x i * Real.exp (x i / T) = C) ∧
                |T - (grid j.castSucc + grid j.succ) / 2| ≤
                  (grid j.succ - grid j.castSucc) / 2 ∧
                ((∃ i < n, x i ≠ 0) →
                  ∀ T' > 0, (∑ i ∈ Finset.range n, x i * Real.exp (x i / T') = C) → T' = T)) ∧
          (state 0 < C →
            ∀ T ≥ grid 0, ∑ i ∈ Finset.range n, x i * Real.exp (x i / T) ≠ C) ∧
          (C < state (Fin.last (m + 1)) →
            ∀ T, 0 < T → T ≤ grid (Fin.last (m + 1)) →
              ∑ i ∈ Finset.range n, x i * Real.exp (x i / T) ≠ C) := by
  sorry

end OMA.S_mo_128672
