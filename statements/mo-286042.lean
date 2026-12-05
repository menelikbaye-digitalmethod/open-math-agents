import Mathlib

/-!
# Stationary distribution of mixture of Markov Chain with complete Markov Chain

Source: https://mathoverflow.net/questions/286042
Credit: @Aryan-Poonacha

Given α in [0,1], can one find an expression for the stationary distribution
of αP + (1−α)E/n depending on π and the uniform probability row?
The author confirms in the comments that the data are the stationary rows,
for a finite state space. The later question about two arbitrary chains is omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here
are this submission's own.
-/

namespace OMA.S_mo_286042

open scoped BigOperators

theorem main :
    ¬ (∀ (n : ℕ), 0 < n →
      ∀ (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 →
      ∃ F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
        ∀ (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ),
          (∀ i j, 0 ≤ P i j) →
          (∀ i, (∑ j, P i j) = 1) →
          (∀ i j : Fin n, ∃ k : ℕ, 0 < (P ^ k) i j) →
          (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
          Matrix.vecMul p P = p →
          let q := F p (fun _ => (1 : ℝ) / (n : ℝ))
          let Q : Matrix (Fin n) (Fin n) ℝ :=
            fun i j => a * P i j + (1 - a) / (n : ℝ)
          (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ Matrix.vecMul q Q = q) := by
  sorry

end OMA.S_mo_286042
