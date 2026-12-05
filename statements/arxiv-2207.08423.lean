import Mathlib

/-!
# Symmetry of the reflected shifted-Legendre kernel

Mathieu Bajodek, Alexandre Seuret, and Frédéric Gouaisbaut,
*On the necessity of sufficient LMI conditions for time-delay systems arising
from Legendre approximation*, Appendix A, Property 1(iii), equation (50).
https://arxiv.org/abs/2207.08423

The matrix product in (50) is a scalar kernel times the identity on the signal
coordinates. Its weights are the diagonal entries of the inverse Legendre Gram
matrix. The shifted Legendre convention in (4) evaluates the Mathlib polynomial
at one minus the paper's argument.
-/

namespace OMA.S_arxiv_2207_08423

noncomputable def legendre (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval (1 - x) (Polynomial.shiftedLegendre k)

noncomputable def kernel (n m : ℕ) (x y : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * legendre k x * legendre k y) • 1

theorem main : ∀ (n m : ℕ) (h a b : ℝ), 0 < n → 0 < m → 0 < h →
    a ∈ Set.Icc (-h) 0 → b ∈ Set.Icc (-h) 0 →
    kernel n m ((h - a) / (2 * h)) ((h + b) / (2 * h)) =
      kernel n m ((h - b) / (2 * h)) ((h + a) / (2 * h)) := by
  sorry

end OMA.S_arxiv_2207_08423
