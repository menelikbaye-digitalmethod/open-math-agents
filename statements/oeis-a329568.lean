import Mathlib

/-!
# OEIS A329568: Exactly 9 prime sums among six consecutive terms, lexicographically earliest

Source: https://oeis.org/A329568
Credit: Sudharsan Rajendiran

A329568 is the lexicographically earliest sequence of distinct positive integers `a(1), a(2), ...`
such that for all `n ≥ 1`, exactly 9 of the 15 sums `a(n+i) + a(n+j)`, `0 ≤ i < j < 6`, are prime.
The OEIS entry (M. F. Hasler) conjectures that it is a permutation of the positive integers.

Conventions: `Valid f` says `f 1, f 2, ...` are distinct positive integers with the prime-sum
condition for every window starting at `n ≥ 1`. The sequence is the lexicographically earliest
valid infinite sequence: `terms k` lists `a(1), ..., a(k)`, and each new term is the least value
keeping the prefix extendable to a valid infinite sequence (as the entry notes, the plain greedy
choice is not enough at `a(4)`). The listed data are distinct and satisfy all window conditions
(checked numerically). The permutation claim is `Set.BijOn` from the indices `n ≥ 1`.
-/

namespace OMA.S_oeis_a329568

/-- The number of pairs `0 ≤ i < j < 6` such that `f (n + i) + f (n + j)` is prime. -/
def primeSums (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range 6 ×ˢ Finset.range 6).filter
    (fun p => p.1 < p.2 ∧ (f (n + p.1) + f (n + p.2)).Prime)).card

/-- `f 1, f 2, ...` are distinct positive integers with exactly 9 prime sums in every window. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ Set.InjOn f {n | 1 ≤ n} ∧ ∀ n, 1 ≤ n → primeSums f n = 9

/-- The list `l` (read as `a(1), a(2), ...`) is the beginning of some valid infinite sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f (i + 1) = l.getD i 0

/-- `terms k` = `[a(1), ..., a(k)]`: each term is the least value keeping the prefix extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A329568(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a329568
