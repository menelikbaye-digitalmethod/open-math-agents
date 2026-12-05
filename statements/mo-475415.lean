import Mathlib

/-!
# Can P-recursive functions assume only prime values?

Source: https://mathoverflow.net/questions/475415
Credit: @JeremyDevs

Question (MathOverflow 475415, R. Stanley, 2024). A function `f : {0, 1, ...} → ℝ` is
P-recursive if it satisfies a recurrence
`P_d(n) f(n+d) + P_{d-1}(n) f(n+d-1) + ⋯ + P_0(n) f(n) = 0` for `n ≥ 0`, where each
`P_i(n) ∈ ℝ[n]` and `P_d(n) ≠ 0`. Suppose that `f` is an unbounded integer-valued P-recursive
function. Is `f(n)` composite for infinitely many `n`? ("Surely this must be true.")

`main` states the affirmative answer to this first (main) question.

Conventions:
* `f : ℕ → ℤ`, the coefficient polynomials are `P : Fin (d+1) → ℝ[X]` with `P (Fin.last d) ≠ 0`
  (a nonzero polynomial).
* Unbounded means `|f n|` exceeds every bound; `f(n)` composite means `|f(n)| > 1` and `|f(n)|`
  is not prime.
-/

namespace OMA.S_mo_475415

open Polynomial in
/-- An unbounded integer-valued P-recursive function takes composite values infinitely often. -/
theorem main : ∀ (f : ℕ → ℤ) (d : ℕ) (P : Fin (d + 1) → ℝ[X]), P (Fin.last d) ≠ 0 →
    (∀ n : ℕ, ∑ i : Fin (d + 1), (P i).eval (n : ℝ) * (f (n + i) : ℝ) = 0) →
    (∀ B : ℕ, ∃ n, B < (f n).natAbs) →
    {n : ℕ | 1 < (f n).natAbs ∧ ¬ (f n).natAbs.Prime}.Infinite := by
  sorry

end OMA.S_mo_475415
