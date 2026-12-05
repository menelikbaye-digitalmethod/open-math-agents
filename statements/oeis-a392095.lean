import Mathlib

/-!
# A392095: Array read by downward antidiagonals: A(n,k) = A(n-1,k+1) + Sum_{j=0..k} A(n-1,j)*A(k-j,0) with A(0,k) = 1.

Source: https://oeis.org/A392095 (OEIS Foundation, CC BY-SA 4.0)
Related entry: https://oeis.org/A088713
Credit: @marcusbuffett

Entry A392095, offset 0.
Data: 1, 1, 2, 1, 4, 6, 1, 10, 18, 24, 1, 34, 64, 94, 118, ...
Formula section:
  Conjecture: A(n,0) = A088713(n+1).

A088713 is the sequence whose g.f. A(x) satisfies A(x/A(x)) = 1/(1-x).

Formalization notes:
* A n k is the array entry A(n,k) for n, k >= 0. The recurrence refers to the column
  entries A(k-j,0); the definition is well founded on the pair (n+k, n) ordered
  lexicographically.
* P is a power series over the rationals with constant term 1 (as the functional equation
  forces), and P.subst (X * P⁻¹) = (1 - X)⁻¹ is the equation P(x/P(x)) = 1/(1-x).
  It determines P, whose coefficients are A088713.
-/

namespace OMA.S_oeis_a392095

/-- The array A(n,k) of A392095. -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => A n (k + 1) + ∑ j : Fin (k + 1), A n j * A (k - j) 0
termination_by n k => (n + k, n)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (rw [show n + (k + 1) = n + 1 + k by omega]; exact Prod.Lex.right _ (by omega))

theorem main :
    ∀ P : PowerSeries ℚ, PowerSeries.constantCoeff P = 1 →
      P.subst (PowerSeries.X * P⁻¹) = (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ →
      ∀ n : ℕ, (A n 0 : ℚ) = PowerSeries.coeff (n + 1) P := by
  sorry

end OMA.S_oeis_a392095
