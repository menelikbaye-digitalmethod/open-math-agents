import Mathlib

/-!
# OEIS A365453: lexicographically earliest sequence with forward and backward common-factor links

Source: https://oeis.org/A365453
Credit: Sudharsan Rajendiran

A365453 is the lexicographically earliest sequence of distinct positive numbers such that, for
`n > 2`, `a(n)` shares a factor with `a(n-1)`, with `a(n + a(n))` and, if `a(n) < n`, with
`a(n - a(n))`. The entry (Scott R. Shannon) conjectures that the sequence is a permutation of the
positive integers. We state: `a` maps `{n | n ≥ 1}` bijectively onto itself.

Conventions: the sequence is indexed from 1; a sequence is modelled as `f : ℕ → ℕ` whose value at
`0` is ignored. Sharing a factor means `gcd > 1`. Lexicographically earliest is encoded literally:
each term is the least value such that the prefix so far extends to some infinite sequence with
all the required properties.
-/

namespace OMA.S_oeis_a365453

/-- `f` (on indices `n ≥ 1`) has distinct positive terms and, for `n > 2`, `f n` shares a factor
with `f (n - 1)`, with `f (n + f n)` and, if `f n < n`, with `f (n - f n)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧
    ∀ n, 2 < n → 1 < Nat.gcd (f n) (f (n - 1)) ∧ 1 < Nat.gcd (f n) (f (n + f n)) ∧
      (f n < n → 1 < Nat.gcd (f n) (f (n - f n)))

/-- The list `l`, read as `a(1), a(2), ...`, is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f (i + 1) = l.getD i 0

/-- `terms k = [a(1), ..., a(k)]`: each term is the least value keeping the prefix extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A365453(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: A365453 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a365453
