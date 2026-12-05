import Mathlib

/-!
# A sufficient condition for two shifted sum inequalities

Source: https://mathoverflow.net/questions/108309 (Dmitry Karp, CC BY-SA 4.0)

The question asks for a simple sufficient condition for both the unweighted and
binomially weighted inequalities. Monotonicity and concavity on the nonnegative
real axis suffice for a nonnegative continuous function there.
-/

namespace OMA.S_mo_108309

def summand (f : ℝ → ℝ) (x a b : ℝ) (p : ℕ × ℕ) : ℝ :=
  f (x + p.1 + a) * f (x + p.2 + b) - f (x + p.1) * f (x + p.2 + b + a)

theorem main : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Ici 0) →
    (∀ t, 0 ≤ t → 0 ≤ f t) → MonotoneOn f (Set.Ici 0) → ConcaveOn ℝ (Set.Ici 0) f →
    ∀ (m : ℕ) (x a b : ℝ), 0 < m → 0 ≤ x → 0 < a → 0 < b →
      (0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, summand f x a b p) ∧
      (0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose p.1 : ℝ) * summand f x a b p) := by
  sorry

end OMA.S_mo_108309
