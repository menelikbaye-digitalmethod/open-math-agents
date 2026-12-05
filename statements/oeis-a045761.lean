import Mathlib

/-!
# A045761: Define polynomials Pn by P0 = 0, P1 = x, P2 = P1 + P0, P3 = P2 * P1, P4 = P3 + P2, etc. alternately adding or multiplying. For even n > 2k, then first k coefficients of Pn remain unchanged and their values are the first k terms of the sequence.

Source: https://oeis.org/A045761
Credit: @jsnider3

Formalizes the conjecture of Jean-François Alcover (Aug 08 2016) recorded in A045761:
1/d = 0.39952466709679946... = A268107, where a(n) ~ c * d^n / n^(3/2) (Vaclav Kotesovec).
A268107 states it as: lambda is the radius of convergence of the function Sum_{n>=0} A045761(n)*x^n,
that is the constant 1/d computed by Vaclav Kotesovec in A045761.

Conventions:
* `P n` is the polynomial of the name, with natural-number coefficients: P(n) = P(n-1) + P(n-2) for
  even n >= 2 and P(n) = P(n-1) * P(n-2) for odd n >= 3. A045761 has offset 0, and a(m) is the
  coefficient of x^m in P(n) for even n > 2(m + 1), as in the name; `a m` reads it in P(2m + 4).
  This reproduces all 35 listed terms 0, 1, 1, 1, 2, 3, 6, 12, 24, 50, ...
* 1/d is the radius of convergence of Sum a(n) x^n (`radius`): the supremum of the x >= 0 for which
  the series converges.
* A268107's lambda is the Somos constant described by Steven Finch: for k < lambda the sequence
  h(0) = 0, h(1) = k, h(n) = h(n-1) * (1 + h(n-1) - h(n-2)) converges to a limit less than 1, and
  for k > lambda it diverges to infinity. The conjecture lambda = 1/d is stated as this dichotomy with
  threshold 1/d: for 0 < k < 1/d the sequence `h k` converges to a limit less than 1, and for
  k > 1/d it tends to infinity. (This is equivalent to lambda = 1/d, as lambda is the threshold of
  that dichotomy; the case k = 1/d is not part of the claim.)
-/

namespace OMA.S_oeis_a045761

open Polynomial

/-- The polynomials of A045761, alternately adding and multiplying. -/
noncomputable def P : ℕ → ℕ[X]
  | 0 => 0
  | 1 => X
  | n + 2 => if (n + 2) % 2 = 0 then P (n + 1) + P n else P (n + 1) * P n

/-- A045761 (offset 0). -/
noncomputable def a (m : ℕ) : ℕ := (P (2 * m + 4)).coeff m

/-- The radius of convergence 1/d of Sum a(n) x^n. -/
noncomputable def radius : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ Summable (fun n : ℕ => (a n : ℝ) * x ^ n)}

/-- Finch's Somos sequence h(0) = 0, h(1) = k, h(n) = h(n-1) * (1 + h(n-1) - h(n-2)). -/
noncomputable def h (k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => k
  | n + 2 => h k (n + 1) * (1 + h k (n + 1) - h k n)

/-- Alcover's conjecture recorded in A045761: the radius of convergence 1/d is the Somos constant
lambda of A268107. -/
theorem main :
    (∀ k : ℝ, 0 < k → k < radius →
      ∃ L : ℝ, L < 1 ∧ Filter.Tendsto (h k) Filter.atTop (nhds L)) ∧
    (∀ k : ℝ, radius < k → Filter.Tendsto (h k) Filter.atTop Filter.atTop) := by
  sorry

end OMA.S_oeis_a045761
