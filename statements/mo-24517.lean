import Mathlib

/-!
# Dedekind-esque sums

Source: https://mathoverflow.net/questions/24517
Credit: @zarnab222-dev

Given reals a, b, f(x) is the integer nearest to a x + b, S_n = sum_(k=0)^n (n - 2k) f(n - k)
and s_n = a n (n+1) (n+2) / 6. The question asks about irrational a and states: when a is
rational, it is easy to show that |S_n - s_n| is O(n). This states that assertion: for every
rational a and every real b there is a constant C with |S_n - s_n| <= C n for all n. The
nearest integer is Mathlib round (ties rounded up); f is evaluated at natural arguments, and
O(n) is rendered as a bound C n valid for every n (n = 0 included).
-/

namespace OMA.S_mo_24517

/-- The nearest integer to `a x + b`. -/
noncomputable def f (a : ℚ) (b : ℝ) (x : ℕ) : ℤ := round ((a : ℝ) * x + b)

/-- `S_n = ∑_{k=0}^{n} (n - 2k) f(n - k)`. -/
noncomputable def S (a : ℚ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((n : ℝ) - 2 * k) * (f a b (n - k) : ℝ)

theorem main : ∀ a : ℚ, ∀ b : ℝ, ∃ C : ℝ, ∀ n : ℕ,
    |S a b n - (a : ℝ) * n * (n + 1) * (n + 2) / 6| ≤ C * n := by
  sorry

end OMA.S_mo_24517
