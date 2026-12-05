import Mathlib

/-!
# OEIS A329449: exactly four primes among pairwise sums of any four consecutive terms

Source: https://oeis.org/A329449
Credit: Sudharsan Rajendiran

A329449 (offset 0) is the lexicographically earliest sequence of distinct nonnegative integers such
that, for any n >= 0, exactly four of the six sums a(n+i) + a(n+j), 0 <= i < j <= 3, are prime
(counted with multiplicity). M. F. Hasler conjectures that every nonnegative integer eventually
appears, i.e. that the sequence (which is infinite) is a permutation of the nonnegative integers.
We state: the lexicographically earliest infinite such sequence is a bijection `ℕ → ℕ`.

Conventions: since the entry allows backtracking, we encode lexicographically earliest literally
rather than via a greedy rule: `Valid f` says `f` is injective and every window of four consecutive
terms has exactly four prime pairwise sums; `Extendable l` says the list `l` (read as
`a(0), a(1), ...`) is a prefix of some valid `f`; each term is the least value keeping the prefix
extendable. If no valid sequence existed, every term would be the junk value `sInf ∅ = 0` and the
bijectivity claim would fail, so the statement also asserts existence. A depth-first search with
backtracking reproduces the listed data (checked numerically).
-/

namespace OMA.S_oeis_a329449

/-- The number of primes among the six pairwise sums of `w, x, y, z`. -/
def primeSums (w x y z : ℕ) : ℕ :=
  ([w + x, w + y, w + z, x + y, x + z, y + z].filter fun s => decide s.Prime).length

/-- `f` is injective and every four consecutive terms have exactly four prime pairwise sums. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ ∀ n, primeSums (f n) (f (n + 1)) (f (n + 2)) (f (n + 3)) = 4

/-- The list `l` (read as `a(0), a(1), ...`) is the beginning of some valid infinite sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k` = `[a(0), ..., a(k-1)]`: each term is the least value keeping the prefix extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A329449(n), offset 0. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a329449
