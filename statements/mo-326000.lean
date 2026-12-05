import Mathlib

/-!
# Bounding the $L^2$ norm of a polynomial from below

Source: https://mathoverflow.net/questions/326000
Credit: @Aryan-Poonacha

For $-1 < a < b < 1$, does there exist $c>0$ such that
 \begin{equation}
\int_a^b |\varphi_k(x)|^2 dx \geq c \quad
\end{equation}
 for any even $k \in \mathbb{N} \cup \{0\}$?
The coefficients below use the rising Pochhammer polynomials evaluated at the
two parameters in the question. The separate odd-power family mentioned in
the final comment of the question is left out. There was no accepted answer
on 2026-11-29. The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_326000

open Polynomial MeasureTheory

noncomputable def amplitude (σ : ℝ) (k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (k.choose j : ℝ) * (ascPochhammer ℝ j).eval (k + σ + 1/2) /
    (ascPochhammer ℝ j).eval (1/2)

noncomputable def phi (σ : ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), monomial (2*j) (amplitude σ k j)

theorem main : ∀ σ : ℝ, 0 < σ → ∀ a b : ℝ, -1 < a → a < b → b < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, Even k →
      c ≤ ∫ x in a..b, |(phi σ k).eval x| ^ 2 := by
  sorry

end OMA.S_mo_326000
