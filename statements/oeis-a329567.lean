import Mathlib

/-!
# OEIS A329567: Exactly 7 prime sums among six consecutive terms, lexicographically earliest

Source: https://oeis.org/A329567
Credit: Sudharsan Rajendiran

A329567 is the lexicographically earliest sequence of distinct nonnegative integers
`a(0), a(1), ...` such that for all `n ≥ 0`, exactly 7 of the 15 sums `a(n+i) + a(n+j)`,
`0 ≤ i < j < 6`, are prime. The OEIS entry (M. F. Hasler) conjectures that it is a permutation of
the nonnegative integers.

Conventions: offset 0. `Valid f` says `f 0, f 1, ...` are distinct with the prime-sum condition for
every window starting at `n ≥ 0`. The sequence is the lexicographically earliest valid infinite
sequence: `terms k` lists `a(0), ..., a(k-1)`, and each new term is the least value keeping the
prefix extendable to a valid infinite sequence. The listed data are distinct and satisfy all window
conditions (checked numerically). The permutation claim is `Function.Bijective a`.
-/

namespace OMA.S_oeis_a329567

/-- The number of pairs `0 ≤ i < j < 6` such that `f (n + i) + f (n + j)` is prime. -/
def primeSums (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range 6 ×ˢ Finset.range 6).filter
    (fun p => p.1 < p.2 ∧ (f (n + p.1) + f (n + p.2)).Prime)).card

/-- `f 0, f 1, ...` are distinct nonnegative integers with exactly 7 prime sums in every window. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ ∀ n, primeSums f n = 7

/-- The list `l` (read as `a(0), a(1), ...`) is the beginning of some valid infinite sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k` = `[a(0), ..., a(k-1)]`: each term is the least value keeping the prefix extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A329567(n) (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a329567
