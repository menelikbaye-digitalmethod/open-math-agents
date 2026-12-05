import Mathlib

/-!
# OEIS A337645: smallest number with two distinct prime factors still missing from A336957

Source: https://oeis.org/A337645
Credit: Sudharsan Rajendiran

A336957 (the Enots Wolley sequence) is the lexicographically earliest infinite sequence of distinct
positive numbers such that, for `n > 2`, `a(n)` has a common factor with `a(n-1)` but not with
`a(n-2)`. A337645(n) is (for `n ≥ 2`) the smallest number with at least two different prime
factors that is missing from A336957 after A336957(n) has been found. The entry states the
conjecture that every number with at least two different prime factors eventually appears in
A336957 (equivalently, A337645 is unbounded). We state that conjecture.

Conventions: indexed from 1; a sequence is modelled as `f : ℕ → ℕ` whose value at `0` is ignored.
A common factor means `gcd > 1`. Lexicographically earliest infinite sequence is encoded literally:
each term is the least value such that the prefix so far extends to an infinite valid sequence.
-/

namespace OMA.S_oeis_a337645

/-- `f` (on indices `n ≥ 1`) has distinct positive terms and, for `n > 2`, `f n` has a common
factor with `f (n - 1)` but not with `f (n - 2)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧
    ∀ n, 2 < n → 1 < Nat.gcd (f n) (f (n - 1)) ∧ Nat.gcd (f n) (f (n - 2)) = 1

/-- The list `l`, read as `a(1), a(2), ...`, is the beginning of some valid infinite sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f (i + 1) = l.getD i 0

/-- `terms k = [A336957(1), ..., A336957(k)]`: each term is the least value keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A336957(n) for `n ≥ 1`. -/
noncomputable def A336957 (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: every number with at least two different prime factors appears in A336957. -/
theorem main : ∀ m : ℕ, 2 ≤ m.primeFactors.card → ∃ n : ℕ, 1 ≤ n ∧ A336957 n = m := by
  sorry

end OMA.S_oeis_a337645
