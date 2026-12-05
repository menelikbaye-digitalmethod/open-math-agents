import Mathlib

/-!
# OEIS A351496: common factor with the largest previous term, none with the second largest

Source: https://oeis.org/A351496
Credit: Sudharsan Rajendiran

A351496 is the lexicographically earliest infinite sequence of distinct positive numbers such that,
for `n > 2`, `a(n)` has a common factor with the largest previous term but not with the second
largest previous term. Scott R. Shannon (May 2022) conjectured that the sequence is a permutation of
the positive integers; we state that conjecture.

Conventions: sequences are `f : ℕ → ℕ` indexed from 1 (the value `f 0` is ignored). A sequence is
valid if its terms `f 1, f 2, ...` are positive and distinct and, for `n > 2`, with `M` and `S` the
largest and second largest of `f 1, ..., f (n-1)`, `gcd(f n, M) > 1` and `gcd(f n, S) = 1`.
Lexicographically earliest infinite is encoded literally: a finite list `l` is extendable if some
valid sequence starts with `l`, and each term is the least value keeping the prefix extendable
(the entry describes an equivalent greedy rule; we do not use it). `a 0` is a placeholder outside the
offset, and the permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a351496

/-- The largest of `f 1, ..., f (n-1)` (`0` if there is none). -/
def largest (f : ℕ → ℕ) (n : ℕ) : ℕ := ((Finset.Icc 1 (n - 1)).image f).sup id

/-- The second largest of `f 1, ..., f (n-1)` (`0` if there is none). -/
def second (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (((Finset.Icc 1 (n - 1)).image f).erase (largest f n)).sup id

/-- `f 1, f 2, ...` are distinct positive numbers satisfying the gcd conditions for `n > 2`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧
    ∀ n, 2 < n → 1 < Nat.gcd (f n) (largest f n) ∧ Nat.gcd (f n) (second f n) = 1

/-- The list `l` (read as `a(1), a(2), ...`) is the beginning of some valid infinite sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f (i + 1) = l.getD i 0

/-- `terms k` = `[a(1), ..., a(k)]`: each term is the least value keeping the prefix extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A351496(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a351496
