import Mathlib

/-!
# The generalized S-procedure for polynomial inequalities

Erfan Shakhesi, W. P. M. H. Heemels, and Alexander Katriniok,
*Synthesis of Discrete-time Control Barrier Functions for Polynomial Systems Based on
Sum-of-Squares Programming*, Lemma 7.
https://arxiv.org/abs/2504.19330

A sum-of-squares multiplier for each defining inequality of a basic semialgebraic set
certifies nonnegativity of a target polynomial if the residual is globally nonnegative.
A positive constant margin gives the strict variant. In both cases, a sum-of-squares
residual is an alternative certificate.
-/

namespace OMA.S_arxiv_2504_19330

open scoped BigOperators

def IsSOS {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (s : Fin k → MvPolynomial (Fin n) ℝ), p = ∑ j, s j ^ 2

theorem main : ∀ {n I : ℕ} (w : Fin I → MvPolynomial (Fin n) ℝ)
    (l : MvPolynomial (Fin n) ℝ),
    ((∃ p : Fin I → MvPolynomial (Fin n) ℝ, (∀ i, IsSOS (p i)) ∧
      ((∀ x, 0 ≤ MvPolynomial.eval x (l - ∑ i, p i * w i)) ∨
        IsSOS (l - ∑ i, p i * w i))) →
      ∀ x, (∀ i, 0 ≤ MvPolynomial.eval x (w i)) → 0 ≤ MvPolynomial.eval x l) ∧
    ((∃ (ε : ℝ) (p : Fin I → MvPolynomial (Fin n) ℝ), 0 < ε ∧ (∀ i, IsSOS (p i)) ∧
      ((∀ x, 0 ≤ MvPolynomial.eval x (l - MvPolynomial.C ε - ∑ i, p i * w i)) ∨
        IsSOS (l - MvPolynomial.C ε - ∑ i, p i * w i))) →
      ∀ x, (∀ i, 0 ≤ MvPolynomial.eval x (w i)) → 0 < MvPolynomial.eval x l) := by
  sorry

end OMA.S_arxiv_2504_19330
