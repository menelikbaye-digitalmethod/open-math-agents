import Mathlib

/-!
# A Dirichlet (Abel summation) bound on integer intervals

Source: https://arxiv.org/abs/2005.07581, Lemma `DirichletSumLemma` (Daniel Eceizabarrena and
Renato Lucà, "Convergence over fractals for the periodic Schrödinger equation"): let `I` be an
integer interval, `a_k ≥ 0` real and `b_k` complex with `a_{k+1} ≤ a_k` and
`|∑_{k ∈ I'} b_k| ≤ C` for every integer interval `I' ⊆ I`. Then
`|∑_{k ∈ I'} a_k b_k| ≤ C a_{L(I')}` for every integer interval `I' ⊆ I`, where `L(I')` is the left
end point; if instead `a_{k+1} ≥ a_k`, the bound is `C a_{R(I')}` (right end point).

Conventions: `I = [L, R] = Finset.Icc L R` in `ℤ`; the hypotheses on `a` are required for the
indices in `I` (`a_k ≥ 0` for `k ∈ I`, the monotonicity for `k, k + 1 ∈ I`), and the integer
intervals `I'` are the nonempty `Icc m n` with `L ≤ m ≤ n ≤ R` (the end points `L(I')`,
`R(I')` are only defined for nonempty intervals). `|·|` is the complex norm.

Not stated: the paper's main results on pointwise convergence over fractals and the open
problem in its abstract.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2005_07581

/-- Abel summation bound: for nonincreasing `a ≥ 0` the sum `∑_{K₁ ≤ k ≤ K₂} a_k b_k` is at most
`C a_{K₁}` in norm, and for nondecreasing `a ≥ 0` at most `C a_{K₂}`, when all partial sums of `b`
over subintervals of `[L, R]` are bounded by `C`. -/
theorem main : ∀ (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ),
    (∀ k, L ≤ k → k ≤ R → 0 ≤ a k) →
    (∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C) →
    ((∀ k, L ≤ k → k + 1 ≤ R → a (k + 1) ≤ a k) →
      ∀ K1 K2, L ≤ K1 → K1 ≤ K2 → K2 ≤ R →
        ‖∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k‖ ≤ C * a K1) ∧
    ((∀ k, L ≤ k → k + 1 ≤ R → a k ≤ a (k + 1)) →
      ∀ K1 K2, L ≤ K1 → K1 ≤ K2 → K2 ≤ R →
        ‖∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k‖ ≤ C * a K2) := by
  sorry

end OMA.S_arxiv_2005_07581
