import Mathlib

/-!
# Sum of holomorphic squares?

Source: https://mathoverflow.net/questions/447322
Credit: @jaredwilder

READING CHOICES (every choice made turning the source into Lean, one per line):
- The variable z ranges over R^n and u, H are real valued, so holomorphic is read as real analytic: Mathlib ContDiff R omega.
- The size m is ARBITRARY, as in the question: u(z) in R^m and H(z) an m by m real matrix.
- H(z) symmetric positive definite for every z, the hypothesis the question itself states, is Mathlib Matrix.PosDef for every z.
- u and H holomorphic means every coordinate of u and every entry of H is ContDiff R omega in z.
- f(z) = u^T H u is the dot product of u z with H z applied to u z.
- The question asks under what condition f is a sum of squares of holomorphic g_k, and whether anything better than
  distinct eigenvalues is known. The claim: under the hypothesis as stated NO further condition is needed (nothing about
  the eigenvalues), and p = m squares of functions analytic on all of R^n always suffice.
- NOT covered: the closing remark of the asker, where 0 may be an eigenvalue of H (H only positive semidefinite).
  That is a different claim and is not stated here.
-/

namespace OMA.S_mo_447322

open scoped ContDiff
open Matrix

/-- For every m: if H(z) is positive definite and u, H are real analytic, then u^T H u is a sum of m squares of
real analytic functions. -/
theorem main :
    ∀ (n m : ℕ) (u : (Fin n → ℝ) → Fin m → ℝ) (H : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ),
      (∀ i, ContDiff ℝ ω (fun z => u z i)) →
      (∀ i j, ContDiff ℝ ω (fun z => H z i j)) →
      (∀ z, (H z).PosDef) →
      ∃ g : Fin m → (Fin n → ℝ) → ℝ, (∀ k, ContDiff ℝ ω (g k)) ∧
        ∀ z, u z ⬝ᵥ (H z *ᵥ u z) = ∑ k, (g k z) ^ 2 := by
  sorry

end OMA.S_mo_447322
