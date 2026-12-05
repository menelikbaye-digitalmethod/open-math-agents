import Mathlib

/-!
# Spectrum of a symmetric Toeplitz operator

Source: https://mathoverflow.net/questions/69419
Credit: @Aryan-Poonacha

The question considers the operator on ℓ² given by the infinite symmetric Toeplitz matrix with
entry a_|i-j| at (i, j), for a real sequence a_0, a_1, .... Its first question: what conditions
must there be on the a_i for the operator to be compact, and is it enough for the sum of the
a_i^2 to be finite?

Here ℓ² is read as the real space `lp (fun _ : ℕ => ℝ) 2`, since the a_i are real, with standard
basis `lp.single 2 j 1`, and
`T` is a bounded operator whose matrix has entry a_|i-j| at (i, j), i.e. the i-th coordinate of
T e_j is a_|i-j|. `main` states the answers: such an operator is compact exactly when every a_k
is 0 (the source answer: there are no nonzero compact Toeplitz operators), and square
summability of a is not enough. The other two questions (approximating eigenvalues by finite
sections, and a closed form for the eigenvalues) are not stated.
-/

namespace OMA.S_mo_69419

theorem main :
    (∀ (a : ℕ → ℝ) (T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2),
      (∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
      (IsCompactOperator T ↔ ∀ k, a k = 0)) ∧
    ¬ (∀ a : ℕ → ℝ, Summable (fun i => a i ^ 2) →
      ∀ T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2,
        (∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
        IsCompactOperator T) := by
  sorry

end OMA.S_mo_69419
