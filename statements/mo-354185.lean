import Mathlib

/-!
# Variational forms of non-convex functions

Source: https://mathoverflow.net/questions/354185
Credit: @jaredwilder

READING CHOICES:
- The question asks when minimizing a non-convex function agrees with minimizing its Fenchel biconjugate.
- We assume the original minimum is attained, as required by the source's notation using min rather than inf.
- The variables range over arbitrary types U and V with a real-valued pairing, not necessarily finite-dimensional; this includes pairings of a real vector space with its dual.
- The pairing has a zero dual element whose pairing with every primal point is zero.
- Supremum and infimum are taken in the extended reals EReal so unbounded Fenchel conjugates are treated faithfully.
- No convexity assumption is imposed on f.
-/
namespace OMA.S_mo_354185

noncomputable def fenchelConjugate {U V : Type} (pair : U → V → ℝ) (f : U → ℝ)
    (w : V) : EReal :=
  ⨆ x : U, ((pair x w - f x : ℝ) : EReal)

noncomputable def fenchelBiconjugate {U V : Type} (pair : U → V → ℝ) (f : U → ℝ)
    (x : U) : EReal :=
  ⨆ w : V, (((pair x w : ℝ) : EReal) - fenchelConjugate pair f w)

/-- Equality of the minima of a function and its Fenchel biconjugate,
without any convexity hypothesis, provided a minimum is attained. -/
theorem main :
    ∀ (U V : Type) (pair : U → V → ℝ) (zeroDual : V)
      (f : U → ℝ) (x₀ : U),
      (∀ x, pair x zeroDual = 0) →
      (∀ x, f x₀ ≤ f x) →
      (⨅ x : U, fenchelBiconjugate pair f x) = ((f x₀ : ℝ) : EReal) := by
  sorry

end OMA.S_mo_354185
