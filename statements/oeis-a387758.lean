import Mathlib

/-!
# OEIS A387758: alternating share-a-factor / coprime rule

Source: https://oeis.org/A387758
Credit: Sudharsan Rajendiran

A387758 is the lexicographically earliest infinite sequence of distinct positive numbers such that,
for `n > 2`, if `a(n-1) > a(n-2)` then `a(n)` shares a factor with `a(n-1)` and is coprime to
`a(n-2)`, and if `a(n-1) < a(n-2)` then `a(n)` is coprime to `a(n-1)` and shares a factor with
`a(n-2)`. Scott R. Shannon (September 2025) conjectures that the sequence is a permutation of the
positive integers.

Conventions: sequences are `f : ℕ → ℕ` indexed from 1 (the value at 0 is ignored); sharing a factor
is `1 < Nat.gcd`. `Good f` says that `f` is an infinite sequence with the required properties.
Lexicographically earliest is realised greedily: `terms k = [a(1), ..., a(k)]` and `a(k+1)` is the
least `v` such that some good sequence extends `terms k` with `f (k+1) = v`. The conjecture is
stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a387758

/-- The rule for `a(n)` given `a(n-2) = p` and `a(n-1) = q`. -/
def Rule (p q v : ℕ) : Prop :=
  (p < q → 1 < Nat.gcd v q ∧ Nat.gcd v p = 1) ∧ (q < p → Nat.gcd v q = 1 ∧ 1 < Nat.gcd v p)

/-- `f` (indexed from 1) is an infinite sequence of distinct positive numbers obeying the rule. -/
def Good (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧
    ∀ n, 3 ≤ n → Rule (f (n - 2)) (f (n - 1)) (f n)

/-- `terms k = [a(1), ..., a(k)]`, built by the lexicographically earliest choice. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++
      [sInf {v | ∃ f, Good f ∧ (∀ i < k, f (i + 1) = (terms k).getD i 0) ∧ f (k + 1) = v}]

/-- A387758(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a387758
