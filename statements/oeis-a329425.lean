import Mathlib

/-!
# OEIS A329425: six primes among pairwise sums of any 5 consecutive terms

Source: https://oeis.org/A329425
Credit: Sudharsan Rajendiran

A329425 is the lexicographically first sequence of distinct nonnegative integers such that, for all
`n ≥ 0`, six among the ten sums `a(n+i) + a(n+j)` with `0 ≤ i < j < 5` are prime. The entry
conjectures that the sequence is a permutation of the nonnegative integers (all `n ≥ 0` appear); we
state that conjecture.

Conventions: sequences are `f : ℕ → ℕ` indexed from 0 (offset 0). A sequence is valid if it is
injective and every window `f n, ..., f (n+4)` has exactly six prime pairwise sums (the entry notes
that more than six is impossible, so six among means exactly six). Lexicographically first is
encoded literally: a finite list `l` is extendable if some valid sequence starts with `l`, and each
term is the least value keeping the prefix extendable. The permutation claim is
`Function.Bijective a`.
-/

namespace OMA.S_oeis_a329425

/-- The number of pairs `i < j` in `Fin 5` with `f (n + i) + f (n + j)` prime. -/
def primeSums (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ (f (n + p.1) + f (n + p.2)).Prime)).card

/-- `f` has distinct terms and every 5 consecutive terms have exactly six prime pairwise sums. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ ∀ n, primeSums f n = 6

/-- The list `l` (read as `a(0), a(1), ...`) is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k` = `[a(0), ..., a(k-1)]`: each term is the least value keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A329425(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a329425
