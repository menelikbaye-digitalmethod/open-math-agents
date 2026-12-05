import Mathlib

/-!
# Monicity under the Links-Gould specialization

Ben-Michael Kohli, *The Links-Gould invariant as a classical generalization of the
Alexander polynomial?*, Proposition 3.4.
https://arxiv.org/abs/2505.08296

The two Laurent polynomials are represented by finitely supported coefficient functions.
The specialization identity LG(t, −t⁻¹) = Δ(t²) is the identity recalled in Section 1.
The extreme degrees of LG use the paper's grading i − j and Definition 3.3.
-/

namespace OMA.S_arxiv_2505_08296

def weight (p : ℤ × ℤ) : ℤ := p.1 - p.2

def extremeMonomials (P : (ℤ × ℤ) →₀ ℤ) (lo hi : ℤ × ℤ) : Prop :=
  P lo = 1 ∧ P hi = 1 ∧ Even (lo.1 + lo.2) ∧ Even (hi.1 + hi.2) ∧
    ∀ p ∈ P.support,
      (p ≠ lo → weight lo < weight p) ∧ (p ≠ hi → weight p < weight hi)

noncomputable def specializeCoeff (P : (ℤ × ℤ) →₀ ℤ) (k : ℤ) : ℤ :=
  (P.support.filter fun p => weight p = k).sum fun p =>
    P p * (if Even p.2 then 1 else -1)

def monicAlexander (A : ℤ →₀ ℤ) : Prop :=
  ∃ lo hi : ℤ, (A lo).natAbs = 1 ∧ (A hi).natAbs = 1 ∧
    ∀ j ∈ A.support, lo ≤ j ∧ j ≤ hi

theorem main : ∀ (P : (ℤ × ℤ) →₀ ℤ) (A : ℤ →₀ ℤ),
    (∀ k : ℤ, specializeCoeff P k = if Even k then A (k / 2) else 0) →
    (∃ lo hi, extremeMonomials P lo hi) → monicAlexander A := by
  sorry

end OMA.S_arxiv_2505_08296
