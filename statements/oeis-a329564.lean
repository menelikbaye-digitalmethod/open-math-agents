import Mathlib

/-!
# OEIS A329564: exactly 5 prime sums among 5 consecutive terms, lexicographically earliest

Source: https://oeis.org/A329564
Credit: Sudharsan Rajendiran

A329564 is the lexicographically earliest sequence `a(0), a(1), ...` of distinct nonnegative integers
such that for every `n ≥ 0`, exactly 5 of the 10 sums `a(n+i) + a(n+j)` with `0 ≤ i < j < 5`
are prime (counted with multiplicity, i.e. as pairs `(i, j)`); offset 0. The entry (M. F. Hasler,
2020) states the conjecture that the sequence is a permutation of the nonnegative integers.

Conventions: a candidate sequence is any `a : ℕ → ℕ`; `Good a` says `a` is injective and every
window `a(n), ..., a(n+4)` has exactly 5 prime pairwise sums. `LexLt b a` is the strict
lexicographic order on sequences. The lexicographically earliest good sequence (unique if it exists)
is characterized by `IsEarliest`; the conjecture is stated as: any such sequence is surjective onto
`ℕ` (being injective, it is then a permutation of the nonnegative integers).
-/

namespace OMA.S_oeis_a329564

/-- `a` consists of distinct terms and every 5 consecutive terms have exactly 5 prime pairwise sums. -/
def Good (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧
    ∀ n : ℕ, ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun q => q.1 < q.2 ∧ (a (n + q.1) + a (n + q.2)).Prime)).card = 5

/-- Strict lexicographic order on sequences: `b` is lexicographically smaller than `a`. -/
def LexLt (b a : ℕ → ℕ) : Prop :=
  ∃ n : ℕ, (∀ i < n, b i = a i) ∧ b n < a n

/-- `a` is the lexicographically earliest good sequence. -/
def IsEarliest (a : ℕ → ℕ) : Prop :=
  Good a ∧ ∀ b : ℕ → ℕ, Good b → ¬ LexLt b a

/-- Conjecture: A329564 (the lexicographically earliest good sequence) is a permutation of the
nonnegative integers. -/
theorem main : ∀ a : ℕ → ℕ, IsEarliest a → Function.Surjective a := by
  sorry

end OMA.S_oeis_a329564
