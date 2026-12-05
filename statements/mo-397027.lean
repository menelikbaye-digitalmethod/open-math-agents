import Mathlib

/-! # Tuning parameters of PDEs given a set of data
Source: https://mathoverflow.net/questions/397027

Counterexample to guaranteed existence of a least-squares fit. In one spatial
 dimension on (0,1), use the evolution equation u_t = exp(λ) with homogeneous
 Neumann data and zero initial condition. Observations at time 1 have response
 zero (a constant additive error at the true parameter λ = 0).
-/
namespace OMA.S_mo_397027

theorem main : ∀ (N : ℕ), 0 < N → ∀ (x : Fin N → ℝ),
    (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) →
    ∃ u : ℝ → ℝ → ℝ → ℝ,
      (∀ l t z : ℝ, z ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (fun s => u l s z) (Real.exp l) t) ∧
      (∀ l t : ℝ, ∀ z ∈ ({0,1} : Set ℝ), HasDerivAt (u l t) 0 z) ∧
      (∀ l z, u l 0 z = 0) ∧ (∀ i, u 0 1 (x i) + (-1) = 0) ∧
      ¬ ∃ best : ℝ, ∀ l : ℝ,
        (∑ i : Fin N, (u best 1 (x i) - 0)^2) ≤ ∑ i : Fin N, (u l 1 (x i) - 0)^2 := by sorry

end OMA.S_mo_397027
