import Mathlib

/-!
# Coercive energy bound on the negative Nehari branch

Haining Fan, Marco Squassina, and Jianjun Zhang, *On nodal solutions with a
prescribed number of nodes for a Kirchhoff-type problem*, inequality (2.30)
in the proof of Lemma 2.4, https://arxiv.org/abs/2501.12865.

The squared component norms, Dirichlet energies, and integrals of the p-th
powers are denoted by N, D, and P. The negative Nehari equations and the
componentwise Sobolev estimates give the two lower bounds for the energy.
-/

namespace OMA.S_arxiv_2501_12865

open scoped BigOperators

noncomputable def energy {k : ℕ} (p b : ℝ) (N D P : Fin (k + 1) → ℝ) : ℝ :=
  (∑ i, N i) / 2 + b / 4 * (∑ i, D i) ^ 2 - (∑ i, P i) / p

theorem main :
    ∀ (k : ℕ) (p b S : ℝ) (hp : 2 < p) (hp4 : p < 4)
    (hb : 0 < b) (hS : 0 < S) (N D P : Fin (k + 1) → ℝ)
    (hN : ∀ i, 0 < N i) (hD : ∀ i, 0 ≤ D i)
    (hne : ∀ i, N i + b * D i * (∑ j, D j) = P i)
    (hneg : ∀ i, (4 - p) * P i < 2 * N i)
    (hsob : ∀ i, P i ≤ S ^ (-p / 2) * N i ^ (p / 2)),
    (↑(k + 1) : ℝ) * ((p - 2) / (4 * p)) * S ^ (p / (p - 2))
      ≤ (p - 2) / (4 * p) * (∑ i, N i) ∧
    (p - 2) / (4 * p) * (∑ i, N i)
      ≤ (∑ i, N i) / 4 - (1 / p - 1 / 4) * (∑ i, P i) ∧
    (∑ i, N i) / 4 - (1 / p - 1 / 4) * (∑ i, P i) ≤ energy p b N D P := by
  sorry

end OMA.S_arxiv_2501_12865
