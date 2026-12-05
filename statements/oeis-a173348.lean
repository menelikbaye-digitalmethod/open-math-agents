import Mathlib

/-!
# A173348: Numbers x such that 0 < |x^7 - y^2| < x^(5/2) for some number y.

Source: https://oeis.org/A173348
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A173348 (T. D. Noe, Feb 22 2010), first comment:
Beukers and Stewart conjecture that for coprime integers n and m with n > m >= 2, and for any c >
0, the inequality 0 < |x^n - y^m| < c*X^(1-1/n-1/m) is true for infinitely many positive integers
x and y, where X = max(x^n,y^m).

Conventions:
* The sequence has offset 1 (data 12, 93, 239, 4896, 4904, 6546, 7806, 9104, 20542, 35962, 43783,
  96569, ...).
* The inequality is stated in `ℝ`, with the real power `Real.rpow` (written ^ with a real
  exponent) and X = max(x^n, y^m); infinitely many positive integers x and y means infinitely many
  pairs (x, y) (`Set.Infinite` of a set of pairs).
-/

namespace OMA.S_oeis_a173348

/-- The conjecture recorded in A173348. -/
theorem main : ∀ n m : ℕ, Nat.Coprime n m → m < n → 2 ≤ m → ∀ c : ℝ, 0 < c →
    Set.Infinite {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      0 < |((p.1 : ℝ) ^ n - (p.2 : ℝ) ^ m)| ∧
      |((p.1 : ℝ) ^ n - (p.2 : ℝ) ^ m)| <
        c * (max ((p.1 : ℝ) ^ n) ((p.2 : ℝ) ^ m)) ^ (1 - 1 / (n : ℝ) - 1 / (m : ℝ))} := by
  sorry

end OMA.S_oeis_a173348
