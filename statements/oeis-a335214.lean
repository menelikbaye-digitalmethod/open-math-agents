import Mathlib

/-!
# OEIS A335214: remainders of adjacent pairs rebuild the digits of the sequence

Source: https://oeis.org/A335214
Credit: Sudharsan Rajendiran

For each pair `[a(n), a(n+1)]`, divide the bigger term by the smaller one and keep the remainder. A335214
is the lexicographically earliest sequence of distinct positive integers such that the successive
remainders of the successive pairs, written in decimal one after another, rebuild the digit string of
the sequence itself. It begins `10, 3, 6, 9, 15, 24, 23, ...` (`10 mod 3 = 1`, `6 mod 3 = 0`,
`9 mod 6 = 3`, ...; remainders may exceed 9, e.g. `14`, and then contribute all their digits).
The entry conjectures that it is a permutation of the positive integers. We state that it is injective,
positive-valued and hits every positive integer.

Conventions: sequences are indexed from `0` here (OEIS index `n+1`). The remainder of the pair is
`max x y % min x y`. A number is written with its decimal digits, most significant first, and the
remainder `0` is written as the single digit `0`. The digit string of the first `N` terms of `g` is the
concatenation of these digit lists for `g 0, ..., g (N-1)`. Two infinite digit strings are equal iff
every finite prefix of the one is compatible with every finite prefix of the other (one is a prefix of
the other); both strings are infinite (every number contributes at least one digit). Lexicographically
earliest is with respect to infinite valid sequences: `a n` is the least value `v` such that some valid
sequence agrees with `a` below `n` and takes the value `v` at `n`. The statement holds for every
sequence with this property.
-/

namespace OMA.S_oeis_a335214

/-- Decimal digits of `r`, most significant first, with `0` written as the single digit `0`. -/
def dig (r : ℕ) : List ℕ := if r = 0 then [0] else (Nat.digits 10 r).reverse

/-- Digit string of the first `N` terms of `g`. -/
def digitStr (g : ℕ → ℕ) (N : ℕ) : List ℕ :=
  (List.range N).flatMap (fun i => dig (g i))

/-- The remainder of the pair `[f i, f (i+1)]`: the bigger term modulo the smaller one. -/
def rem (f : ℕ → ℕ) (i : ℕ) : ℕ := max (f i) (f (i + 1)) % min (f i) (f (i + 1))

/-- `f` is a sequence of distinct positive integers whose digit string equals the digit string of
the successive remainders of its adjacent pairs. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧
    ∀ N M : ℕ, digitStr f N <+: digitStr (rem f) M ∨ digitStr (rem f) M <+: digitStr f N

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, a n = sInf {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}

theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a335214
