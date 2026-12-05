import Mathlib

/-!
# Weierstrass-type approximation by the system `x ↦ f(x)^{p_n}`

Source: https://mathoverflow.net/questions/413191
Problem on MathOverflow (CC BY-SA 4.0).

Let `(p_n)` be a sequence of distinct positive real numbers with `∑ 1 / p_n = ∞`. By the
Müntz–Szász theorem, the span of `x ↦ x^{p_n}` is dense in `C[0,1]` modulo constants. The
question asks whether, for a smooth strictly decreasing (or increasing) function
`f : [0,1] → (0, ∞)`, the closure of the span of `{x ↦ f(x)^{p_n} : n ∈ ℕ}` in the supremum
norm is all of `C[0,1]`.

We state the affirmative answer, for every `f` that is continuous, strictly positive and
strictly monotone (increasing or decreasing) on `[0,1]` (in particular for smooth such `f`):
every continuous `g` on `[0,1]` is a uniform limit on `[0,1]` of finite linear combinations
`∑_{n ∈ s} c_n f(x)^{p_n}`.
-/

namespace OMA.S_mo_413191

theorem main :
    ∀ (p : ℕ → ℝ), Function.Injective p → (∀ n, 0 < p n) → ¬ Summable (fun n => (p n)⁻¹) →
    ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) →
    (StrictMonoOn f (Set.Icc 0 1) ∨ StrictAntiOn f (Set.Icc 0 1)) →
    ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 1) → ∀ ε : ℝ, 0 < ε →
    ∃ (s : Finset ℕ) (c : ℕ → ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |g x - ∑ n ∈ s, c n * f x ^ (p n)| < ε := by
  sorry

end OMA.S_mo_413191
