import Mathlib

/-!
# OEIS A274055: a relative of the Hofstadter Q-sequence

Source: https://oeis.org/A274055
Credit: Sudharsan Rajendiran

A274055: a(n) = n for 1 <= n <= 42 and a(n) = a(n - a(n-1)) + a(n - a(n-2)) for n > 42, with the
convention a(n) = 0 for n <= 0. The entry (Nathan Fox) describes the eventual pattern: if the index is
at least 24863, then a(5n) = 24860 * A272613(n - 4972), a(5n+1) = 4, a(5n+2) = 5 * A272611(n - 4972),
a(5n+3) = 5 * A272611(n - 4971), a(5n+4) = 5 * A272612(n - 4971); this pattern lasts as long as
A272611 exists, which is conjectured to be forever. Here
A272611: f(1) = 1, f(n) = f(n - f(n-1)) + A272612(n-1) for n >= 2;
A272612: g(0) = g(1) = 1, g(n) = g(n - f(n)) + g(n - f(n-1)) for n >= 2;
A272613: h(0) = 1, h(n) = h(n - f(n)) + h(n - g(n)) for n >= 1.

We state the conjecture that the pattern lasts forever: there exist sequences satisfying all four
recurrences in which every index used is in the already defined range (so all four sequences are
defined for every index), and the pattern holds for all indices >= 24863.

Conventions: f, g, h : ℕ → ℕ (A272611 from index 1, A272612 and A272613 from index 0; f 0 is
unused); A274055 is a : ℤ → ℤ with a m = 0 for m <= 0. Well-definedness: for f(n) the index
n - f(n-1) lies in [1, n-1]; for g(n) the indices n - f(n), n - f(n-1) lie in [0, n-1]; for h(n)
the indices n - f(n), n - g(n) lie in [0, n-1]; for a(n), n > 42, a(n-1) and a(n-2) are positive
(so the indices are < n; indices <= 0 give 0 by the convention). Under these conditions the sequences
are uniquely determined by the recurrences, so the existential is exactly the claim that they are
defined forever, together with the pattern.
-/

namespace OMA.S_oeis_a274055

theorem main :
    ∃ (f g h : ℕ → ℕ) (a : ℤ → ℤ),
      f 1 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → 1 ≤ f (n - 1) ∧ f (n - 1) < n ∧ f n = f (n - f (n - 1)) + g (n - 1)) ∧
      g 0 = 1 ∧ g 1 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → 1 ≤ f n ∧ f n ≤ n ∧ f (n - 1) ≤ n ∧
        g n = g (n - f n) + g (n - f (n - 1))) ∧
      h 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ f n ∧ f n ≤ n ∧ 1 ≤ g n ∧ g n ≤ n ∧
        h n = h (n - f n) + h (n - g n)) ∧
      (∀ m : ℤ, m ≤ 0 → a m = 0) ∧
      (∀ m : ℤ, 1 ≤ m → m ≤ 42 → a m = m) ∧
      (∀ m : ℤ, 42 < m → 1 ≤ a (m - 1) ∧ 1 ≤ a (m - 2) ∧
        a m = a (m - a (m - 1)) + a (m - a (m - 2))) ∧
      (∀ n : ℕ, 24863 ≤ 5 * n → a (5 * n) = 24860 * (h (n - 4972) : ℤ)) ∧
      (∀ n : ℕ, 24863 ≤ 5 * n + 1 → a (5 * n + 1) = 4) ∧
      (∀ n : ℕ, 24863 ≤ 5 * n + 2 → a (5 * n + 2) = 5 * (f (n - 4972) : ℤ)) ∧
      (∀ n : ℕ, 24863 ≤ 5 * n + 3 → a (5 * n + 3) = 5 * (f (n - 4971) : ℤ)) ∧
      (∀ n : ℕ, 24863 ≤ 5 * n + 4 → a (5 * n + 4) = 5 * (g (n - 4971) : ℤ)) := by
  sorry

end OMA.S_oeis_a274055
