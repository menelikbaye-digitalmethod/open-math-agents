import Mathlib

/-!
# OEIS A050972: friendly pairs and practical numbers

Source: https://oeis.org/A050972
Credit: Sudharsan Rajendiran

A050972 lists the smaller members of friendly pairs ordered by smallest maximal element, the
larger members being A050973; together they run through all friendly pairs `(a, b)`, `a < b`,
`sigma(a)/a = sigma(b)/b` (data: (6,28), (30,140), (80,200), (40,224), ...). Jaycob Coleman
conjectures (Sep 2014): if `a(n)` is in A005153 (practical numbers), then `A050973(n)` is in
A005153. We state: for every friendly pair `a < b`, if `a` is practical then `b` is practical.

Conventions: `sigma n = Sum_{d | n} d`; `a, b` are friendly when `sigma(a) b = sigma(b) a`
(cross-multiplied abundancy). A positive integer `N` is practical if every `k` with `1 <= k <= N`
is a sum of distinct divisors of `N`.
-/

namespace OMA.S_oeis_a050972

/-- The sum of divisors `sigma n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- `N` is a practical number (A005153). -/
def IsPractical (N : ℕ) : Prop :=
  0 < N ∧ ∀ k, 1 ≤ k → k ≤ N → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

theorem main : ∀ a b : ℕ, 0 < a → a < b → sigma a * b = sigma b * a →
    IsPractical a → IsPractical b := by
  sorry

end OMA.S_oeis_a050972
