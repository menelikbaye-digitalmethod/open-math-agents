import Mathlib

/-!
# When the Lie algebra of matrices with zero last rows is Frobenius?

Source: https://mathoverflow.net/questions/208316
Credit: @Aryan-Poonacha

Suppose that $k$ does not divide $n$. How to prove that $\mathcal{A}_{n,k}$
is not a Frobenius Lie algebra, i.e., that for every form
$l \in \mathcal{A}_{n,k}^*$ the bilinear form
$\langle a, b\rangle = l([a, b])$ is degenerate?

The two components of A are the upper left and upper right blocks with the
last k rows suppressed. The displayed pair is the commutator in these
coordinates. Degeneracy means that the left radical has a nonzero element.
No accepted answer appeared when read on 2026-11-29. The comments discuss
the opposite divisibility case. The answer and proof of the stated case are
this submission's own. No other ask is omitted.
-/

namespace OMA.S_mo_208316

theorem main : ∀ (n k : ℕ), k ≤ n → ¬ k ∣ n →
    let A := Matrix (Fin (n - k)) (Fin (n - k)) ℂ × Matrix (Fin (n - k)) (Fin k) ℂ
    ∀ l : A →ₗ[ℂ] ℂ, ∃ a : A, a ≠ 0 ∧
      ∀ b : A, l (a.1 * b.1 - b.1 * a.1, a.1 * b.2 - b.1 * a.2) = 0 := by
  sorry

end OMA.S_mo_208316
