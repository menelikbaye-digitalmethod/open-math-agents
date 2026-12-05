import Mathlib

/-!
# OEIS A359736: digits of a(n) and of dist(a(n), squares) form the same string

Source: https://oeis.org/A359736
Credit: Sudharsan Rajendiran

A359736 is the lexicographically earliest sequence of distinct nonnegative integers such that the
sequence `d(n) = dist(a(n), SQUARES)` (distance to the nearest square, A053188) has the same
sequence of digits, i.e. the concatenation of the decimal expansions of the terms `a(0), a(1), ...`
is the same infinite digit string as that of `d(0), d(1), ...`. The entry (M. F. Hasler and Eric Angelini, Jan 2023) conjectures that it is
a permutation of the nonnegative integers. We state: `a` is a bijection `ℕ → ℕ`.

Conventions: offset 0. `dstr x` is the decimal digit list of `x` (most significant first, `[0]`
for 0), and `cat f N` is the concatenation of `dstr (f 0), ..., dstr (f (N-1))`. Since every term
contributes at least one digit, the two infinite digit strings agree iff for every `N` the two
finite concatenations of the first `N` terms are prefix-comparable; `Valid f` records this together
with distinctness (injectivity). The lexicographically earliest valid sequence is built term by
term: `terms (k+1)` appends the least `m` such that `terms k ++ [m]` is a prefix of some valid
sequence (this needs no assumption on a greedy algorithm). A greedy check of prefix-comparability
reproduces the listed data.
-/

namespace OMA.S_oeis_a359736

/-- The distance from `n` to the nearest square (A053188). -/
noncomputable def dsq (n : ℕ) : ℕ := sInf {t : ℕ | ∃ k : ℕ, (t : ℤ) = |(n : ℤ) - (k : ℤ) ^ 2|}

/-- Decimal digits of `x`, most significant first (`[0]` for `x = 0`). -/
def dstr (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 10 x).reverse

/-- Concatenated digits of the first `N` terms of `f`. -/
def cat (f : ℕ → ℕ) (N : ℕ) : List ℕ := (List.range N).flatMap fun i => dstr (f i)

/-- `f` is a sequence of distinct nonnegative integers whose digit string equals that of
`n ↦ dsq (f n)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧
    ∀ N : ℕ, cat f N <+: cat (fun i => dsq (f i)) N ∨ cat (fun i => dsq (f i)) N <+: cat f N

/-- The list `l` is a prefix of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i, i < l.length → f i = l.getD i 0

/-- `terms k = [a(0), ..., a(k-1)]`, built lexicographically earliest. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A359736(n) (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a359736
