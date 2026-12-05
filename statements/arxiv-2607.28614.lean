import Mathlib

/-!
# Equilibrium of the renewal-time drift

Vinita Mulay, Neeraja Sahasrabudhe, and Debleena Thacker,
*Tampered Memory Elephant Random Walk on One-Dimensional Integer Lattice*,
the equilibrium computation in the proof of Lemma 4.6, using (4.37) and (4.38).
https://arxiv.org/abs/2607.28614

The two mean block lengths determine the affine drift in the renewal-time
recursion. Its unique zero has the two coordinates computed in the paper,
whose sum gives the proposed displacement per renewal cycle.
-/

namespace OMA.S_arxiv_2607_28614

noncomputable def driftMatrix (p t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 * p - 1) * t / (t + s) - 1, 0;
     (2 * p - 1) * s / (t + s), -1]

noncomputable def driftOffset (l t s : ℝ) : Fin 2 → ℝ :=
  ![(2 * l - 1) * t * s / (t + s), (2 * l - 1) * s ^ 2 / (t + s)]

theorem main : ∀ (p l t s : ℝ), p ∈ Set.Icc 0 1 → l ∈ Set.Icc 0 1 →
    1 ≤ t → 1 ≤ s → ∀ x : Fin 2 → ℝ,
    Matrix.mulVec (driftMatrix p t s) x + driftOffset l t s = 0 ↔
      x = ![(2 * l - 1) * t * s / (t + s - (2 * p - 1) * t),
            (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)] := by
  sorry

end OMA.S_arxiv_2607_28614
