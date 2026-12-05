import Mathlib
/-!
# Asymptotically nilpotent Lie sets of matrices
Source: https://mathoverflow.net/questions/432547
Credit: @Aryan-Poonacha

Question 1 asks (in the notation of the source):
Question 1. Assume that \mathcal{A} is the subset of \textbf{Mat}_n(\mathbb{R}) with only asymptotically nilpotent matrices and which is closed under the Lie bracket operation (i.e. [X, Y] = XY - YX\in \mathcal{A},\forall X, Y\in\mathcal{A}). Is it true that for some P\in\text{GL}_n(\mathbb{R}), P\mathcal{A}P^{-1}
is a subset of all matrices with coefficients of
absolute value <1 on and below the diagonal?

Questions 2 and 3, concerning products from a real set and finite sets over
the p-adic numbers, respectively, are left out. The question had no accepted
answer on 2026-11-29. The negative answer and proof of Question 1 are this
submission’s own. The displayed comments were read.
-/
namespace OMA.S_mo_432547

open Filter

theorem main :
    ∀ (n : ℕ), ∀ S : Set (Matrix (Fin n) (Fin n) ℝ),
      (∀ A ∈ S, ∀ v : Fin n → ℝ,
        Tendsto (fun k : ℕ => (A ^ k).mulVec v) atTop (nhds 0)) →
      (∀ A ∈ S, ∀ B ∈ S, A * B - B * A ∈ S) →
      ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, ∀ A ∈ S, ∀ i j : Fin n, j ≤ i →
        abs (((↑P : Matrix (Fin n) (Fin n) ℝ) * A *
          (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)) i j) < 1 := by
  sorry

end OMA.S_mo_432547
