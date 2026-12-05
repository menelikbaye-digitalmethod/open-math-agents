import Mathlib

/-!
# Is Sun's spectral variation bound for normal matrices optimal?

Source: https://mathoverflow.net/questions/396971
Credit: @Aryan-Poonacha
Can the constant $C(n)$ in \eqref{1} be improved?
Yes. The factor √(n(n+1)/2) improves n for n > 1 and equals one
for n = 1. I read the question, its answer and displayed comments on
2026-11-29 UTC. There was no accepted answer. The posted answer quotes
Sun's Frobenius-norm result. The spectral-norm improvement and its
argument here are this submission's own. The further questions about
o(n) and the lower bound are left out.
-/

namespace OMA.S_mo_396971
open scoped BigOperators Matrix.Norms.L2Operator

theorem main :
    ∃ C : ℕ → ℝ, C 1 = 1 ∧
      (∀ n : ℕ, 1 < n → C n < (n : ℝ)) ∧
      ∀ (n : ℕ), 0 < n → ∀ (A B : Matrix (Fin n) (Fin n) ℂ),
        A * A.conjTranspose = A.conjTranspose * A →
        ∀ (a b : Fin n → ℂ),
          A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (a i)) →
          B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (b i)) →
          ∃ σ : Equiv.Perm (Fin n), ∀ i,
            ‖a i - b (σ i)‖ ≤ C n * ‖A - B‖ := by
  sorry
end OMA.S_mo_396971
