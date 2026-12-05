import Mathlib
/-! # Is the no-arbitrage principle a cohomological result?
Source: https://mathoverflow.net/questions/489829

For a nonempty set of assets with positive reversible exchange rates, absence
of a profitable finite closed exchange chain is equivalent to the rates being
a multiplicative coboundary (ratios of positive asset prices).
-/
namespace OMA.S_mo_489829
 def chain {A : Type*} (r : A → A → ℝ) : A → List A → A → ℝ
 | a, [], b => r a b
 | a, x :: xs, b => r a x * chain r x xs b
 theorem main : ∀ (A : Type*) [Nonempty A] (r : A → A → ℝ),
 (∀ a b, 0 < r a b) → (∀ a b, r a b * r b a = 1) →
 ((∀ a xs, chain r a xs a ≤ 1) ↔
 ∃ p : A → ℝ, (∀ a, 0 < p a) ∧ ∀ a b, r a b = p b / p a) := by sorry
end OMA.S_mo_489829
