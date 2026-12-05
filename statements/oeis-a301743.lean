import Mathlib

/-!
# OEIS A301743: lexicographically first sequence whose digits equal the digits of its adjacent sums

Source: https://oeis.org/A301743
Credit: Sudharsan Rajendiran

A301743 is the lexicographically first sequence of positive integers with no duplicate term such
that the concatenation of the decimal digits of its terms is the same digit string as the
concatenation of the decimal digits of all sums of adjacent terms `a(1) + a(2), a(2) + a(3), ...`.
It begins `1, 109, 878, 8, 6, 14, 20, ...` (e.g. `1 + 109 = 110`, `109 + 878 = 987`, and both digit
strings start `1, 1, 0, 9, 8, 7, ...`). The entry conjectures that it is a permutation of the positive
integers. We state that it is injective, positive-valued and hits every positive integer.

Conventions: sequences are indexed from `0` here (OEIS index `n+1`). The digit string of the first `N`
terms is `(List.range N).flatMap (fun i => (Nat.digits 10 (f i)).reverse)` (most significant digit
first), and likewise for the sums. Two infinite digit strings are equal iff every finite prefix of the
one is compatible with every finite prefix of the other (one is a prefix of the other); since all terms
are positive both strings are infinite. Lexicographically first is with respect to infinite valid
sequences: `a n` is the least value `v` such that some valid sequence agrees with `a` below `n` and
takes the value `v` at `n`. The statement holds for every sequence with this property.
-/

namespace OMA.S_oeis_a301743

/-- Digit string (most significant digit first) of the first `N` terms of `g`. -/
def digitStr (g : ℕ → ℕ) (N : ℕ) : List ℕ :=
  (List.range N).flatMap (fun i => (Nat.digits 10 (g i)).reverse)

/-- `f` is a sequence of distinct positive integers whose digit string equals the digit string of
its adjacent sums `f i + f (i+1)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧
    ∀ N M : ℕ, digitStr f N <+: digitStr (fun i => f i + f (i + 1)) M ∨
      digitStr (fun i => f i + f (i + 1)) M <+: digitStr f N

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, a n = sInf {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}

theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a301743
