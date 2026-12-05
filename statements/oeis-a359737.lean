import Mathlib

/-!
# OEIS A359737: lexicographically earliest self-describing sequence for distances to Fibonacci numbers

Source: https://oeis.org/A359737
Credit: Sudharsan Rajendiran

A359737 is the lexicographically earliest sequence of distinct nonnegative integers `a(0), a(1), ...`
such that the sequence `d(n) = A296239(a(n))`, where A296239(m) is the distance from `m` to the
nearest Fibonacci number, has the same sequence of digits: the concatenation of the decimal
expansions of the terms `a(n)` and the concatenation of those of the terms `d(n)` are the same
infinite digit string. The entry (M. F. Hasler and Eric Angelini, Jan 2023) conjectures that this sequence is a
permutation of the nonnegative integers. Since injectivity is part of the definition, we state
that the lexicographically earliest such sequence is surjective.

Conventions: the decimal expansion of `m` is `(Nat.digits 10 m).reverse` for `m > 0` and `[0]` for
`m = 0`. Two infinite digit strings are equal iff every finite prefix of each is a prefix of a
finite prefix of the other; as every term contributes at least one digit, it suffices to compare
the concatenations of the first `n` terms. Lexicographically earliest is taken among all infinite
sequences with the property (`IsLexEarliest`); it agrees with the greedy construction whenever the
greedy construction never gets stuck. We state the conjecture for any lexicographically earliest
sequence.
-/

namespace OMA.S_oeis_a359737

/-- A296239(m): the distance from `m` to the nearest Fibonacci number. -/
noncomputable def fibDist (m : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ k : ℕ, ((Nat.fib k : ℤ) - (m : ℤ)).natAbs = t}

/-- The decimal digits of `m`, most significant first (`[0]` for `m = 0`). -/
def digs (m : ℕ) : List ℕ := if m = 0 then [0] else (Nat.digits 10 m).reverse

/-- The concatenation of the decimal expansions of `f 0, ..., f (n-1)`. -/
def str (f : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).flatMap fun i => digs (f i)

/-- `f` consists of distinct terms, and the digit strings of `f` and of `fibDist ∘ f` agree. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧
    (∀ n : ℕ, ∃ m : ℕ, List.IsPrefix (str f n) (str (fun i => fibDist (f i)) m)) ∧
    (∀ n : ℕ, ∃ m : ℕ, List.IsPrefix (str (fun i => fibDist (f i)) n) (str f m))

/-- `f` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (f : ℕ → ℕ) : Prop :=
  Valid f ∧ ∀ g : ℕ → ℕ, Valid g → ∀ n : ℕ, (∀ i < n, g i = f i) → f n ≤ g n

/-- The lexicographically earliest such sequence is a permutation of the nonnegative integers. -/
theorem main : ∀ f : ℕ → ℕ, IsLexEarliest f → Function.Surjective f := by
  sorry

end OMA.S_oeis_a359737
