import Mathlib

/-!
# Injectivity of f_n(a,b) = (C(n,a)/C(n,b))^(1/(b-a))

Source: https://mathoverflow.net/questions/80550

Credit: @max-otc

The claim: for every n ≥ 2, the function f_n(a,b) = (C(n,a)/C(n,b))^(1/(b-a)) is injective
on the set of pairs (a,b) with 0 ≤ a < b ≤ n and a + b ≠ n.
Conventions: a, b are natural numbers; f_n takes values in ℝ, with the exponent 1/(b-a) computed in ℝ.
The asker conjectures injectivity (the question is asked in that direction).
Not stated here: the side remarks (rationality on b-a=1, irrational algebraicity elsewhere, computer check for n ≤ 675).
-/

namespace OMA.S_mo_80550

/-- The function f_n(a,b) = (C(n,a)/C(n,b))^(1/(b-a)), as a real number. -/
noncomputable def f (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (((n.choose p.1 : ℕ) : ℝ) / ((n.choose p.2 : ℕ) : ℝ)) ^ (1 / ((p.2 : ℝ) - (p.1 : ℝ)))

theorem main : ∀ n : ℕ, 2 ≤ n →
    Set.InjOn (f n) {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 ≤ n ∧ p.1 + p.2 ≠ n} := by
  sorry

end OMA.S_mo_80550
