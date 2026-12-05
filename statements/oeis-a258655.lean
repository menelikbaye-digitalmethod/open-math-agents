import Mathlib

/-!
# OEIS A258655: sign conjecture

Source: https://oeis.org/A258655

Credit: @max-otc

a(n) = A256357(n^2), where exp(Sum_{n>=1} A256357(n) x^n/n) = 1 + Sum_{n>=1} (x^(n^2) + x^(2 n^2)).
Claim (conjecture): a(4n) < 0 for n >= 1, and a(n) > 0 for every n >= 1 not divisible by 4.
Conventions: offset 1. A256357 is computed from the series coefficients c(m) via the
recurrence n c(n) = Sum_{k=1}^{n} b(k) c(n-k), with c(0) = 1.
-/

namespace OMA.S_oeis_a258655

/-- Coefficient of x^m in 1 + Sum_{n>=1} (x^(n^2) + x^(2 n^2)). -/
def c (m : ℕ) : ℤ :=
  if m = 0 then 1 else
    (((Finset.Icc 1 m).filter (fun k => k * k = m)).card : ℤ)
      + (((Finset.Icc 1 m).filter (fun k => 2 * k * k = m)).card : ℤ)

/-- A256357(n): L.g.f. coefficients, from n c(n) = Sum_{k=1}^n b(k) c(n-k). -/
def b (n : ℕ) : ℤ :=
  (n : ℤ) * c n - ∑ k ∈ (Finset.Ico 1 n).attach, b k.1 * c (n - k.1)
termination_by n
decreasing_by
  all_goals
    have h := Finset.mem_Ico.mp k.2
    first | omega | (simp_wf; omega)

/-- A258655(n) = A256357(n^2). -/
def a (n : ℕ) : ℤ := b (n ^ 2)

theorem main : (∀ n : ℕ, 1 ≤ n → a (4 * n) < 0) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (4 ∣ n) → 0 < a n) := by
  sorry

end OMA.S_oeis_a258655
