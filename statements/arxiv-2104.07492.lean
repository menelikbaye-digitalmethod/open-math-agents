import Mathlib

/-!
# Spectral decomposition of the Burgers forcing covariance

Jonathan C. Mattingly, Marco Romito, and Langxuan Su,
*The Gaussian Structure of the Singular Stochastic Burgers Equation*, Lemma 6.9.
https://arxiv.org/abs/2104.07492

In the common eigenbasis of the noise and the periodic Laplacian, the comparison in
Section 2 is uniform two-sided comparison of the noise variance with a spectral power.
The largest exponent is α₀, and the last entry of the lower-exponent sequence is βₙ.
The sum of component variances represents the covariance identity (3.3).
-/

namespace OMA.S_arxiv_2104_07492

def Comparable {ι : Type*} (eigen q : ι → ℝ) (a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ k, c * eigen k ^ a ≤ (q k)^2 ∧ (q k)^2 ≤ C * eigen k ^ a

theorem main :
    ∀ {ι : Type*} (eigen q : ι → ℝ) (n : ℕ) (a₀ : ℝ) (a : Fin (n + 1) → ℝ),
      (∀ k, 1 ≤ eigen k) → StrictAnti (Fin.cons a₀ a) → Comparable eigen q a₀ →
      ∃ q₀ : ι → ℝ, ∃ noise : Fin (n + 1) → ι → ℝ,
        Comparable eigen q₀ a₀ ∧ (∀ i, Comparable eigen (noise i) (a i)) ∧
        ∀ k, (q k)^2 = (q₀ k)^2 + ∑ i, (noise i k)^2 := by
  sorry

end OMA.S_arxiv_2104_07492
