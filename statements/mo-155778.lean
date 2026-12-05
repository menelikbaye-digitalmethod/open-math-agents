import Mathlib

/-!
# Ordinary convergence after continuation of a multiplicative Dirichlet series

Source: https://mathoverflow.net/questions/155778
Credit: @strickvl

The author identifies the partial-sum bound on the primes as the starting
hypothesis. Convergence in the conclusion means convergence in natural order.
The coefficients are indexed by positive integers; the value at zero is unused.
-/

namespace OMA.S_mo_155778

open Filter
open scoped Topology

noncomputable def partialSum (a : ℕ → ℝ) (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) / (n : ℂ) ^ s

def Continues (a : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 1 - ε < s.re} ∧
    ∀ s : ℂ, 1 < s.re → F s = LSeries (fun n => (a n : ℂ)) s

theorem main : ∀ (ε : ℝ), 0 < ε → ∀ (a : ℕ → ℝ), a 1 = 1 →
    (∀ m n : ℕ, 0 < m → 0 < n → a (m * n) = a m * a n) →
    (∀ n : ℕ, 0 < n → |a n| ≤ 1) →
    (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ p ∈ Nat.primesLE N, a p| ≤ C * (N : ℝ) ^ (1 - ε)) →
    Continues a ε → ∀ s : ℂ, 1 - ε / 2 < s.re →
      ∃ z : ℂ, Tendsto (partialSum a s) atTop (𝓝 z) := by
  sorry

end OMA.S_mo_155778
