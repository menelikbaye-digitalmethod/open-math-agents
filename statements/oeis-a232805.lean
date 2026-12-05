import Mathlib

/-!
# OEIS A232805: a(n) is the length of the n-th chunk of nonprimes in this sequence

Source: https://oeis.org/A232805
Credit: Sudharsan Rajendiran

A232805: `a(n)` is the length of the `n`-th chunk of nonprimes in this sequence, the chunks being
separated by primes; it is the lexicographically least such sequence starting with a prime. It is
a self-describing sequence of Eric Angelini, conjectured to be a permutation of the positive
integers. We state: `a` is a bijection from `{n | 1 ≤ n}` onto `{m | 1 ≤ m}`.

Conventions: offset 1 (`a 0 = 0` is junk). As in the data, the terms are distinct positive
integers. Starting with a prime and then alternating a chunk of `f(k)` nonprimes with a prime
means: the primes occur exactly at the positions `pos f 0 = 1` and
`pos f (k+1) = pos f k + f (k+1) + 1`. `Valid f` collects these conditions (for indices `≥ 1`).
The lexicographically least valid sequence is built term by term: `terms (k+1)` appends the least
`m` such that `terms k ++ [m]` is a prefix of some valid sequence. A greedy computation (the
primality of each position is forced by the earlier terms) reproduces the listed data.
-/

namespace OMA.S_oeis_a232805

/-- Positions of the primes in a sequence `f` (indexed from 1) whose `k`-th chunk of nonprimes
has length `f k`. -/
def pos (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => pos f k + f (k + 1) + 1

/-- `f` (indexed from 1) has distinct positive terms, starts with a prime, and its `k`-th chunk of
nonprimes has length `f k`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → 0 < f i) ∧ Set.InjOn f {i | 1 ≤ i} ∧
    ∀ i, 1 ≤ i → ((f i).Prime ↔ ∃ k, i = pos f k)

/-- The list `l = [a(1), ..., a(k)]` is a prefix of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i, i < l.length → f (i + 1) = l.getD i 0

/-- `terms k = [a(1), ..., a(k)]`, built lexicographically least. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A232805(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a232805
