import Mathlib

/-!
# A179832: Position of ones in A179831.

Source: https://oeis.org/A179832
Credit: @K0-3A

The entry (by Antti Karttunen, Aug 03 2010) lists the positions `n ≥ 1` with `A179831(n) = 1`:
`5, 8, 9, 13, 15, 16, 20, 21, ..., 143, 150, 155, 165, 166, 167, ...` (`a(45) = 155`, `a(46) = 165`).
Its comment states the conjecture:

  Look at the central column of A179757. Conjecture, from a(46)=165 onward, all integers >= 165
  present.

We state it as: every integer `m ≥ 165` is a term of A179832, i.e. `A179831(m) = 1` for all
`m ≥ 165`. (Since the data show that exactly `45` of the positions `1, ..., 164` hold a one, this
is the same as `A179832(n) = n + 119` for all `n ≥ 46`. The companion entry A179834, positions of
zeros, says in the same way that it is probably finite with last term `a(119) = 164`.)

The chain of definitions, all by Karttunen, as given in the OEIS.
* `A179831(n) = A179830(4n + 1)` (its formula). Its name calls it a quadrisection of "the fourth
  central column of triangle A122242"; that mention looks like a slip (A122242 starts from another
  tree, and no column of it matches the data), and we use the formula, which reproduces the data.
* A179830: "The first central column of triangle A179757, i.e., A179763(1), A179763(8),
  A179763(17), A179763(28), ...", that is `A179830(n) = A179763((n + 2)^2 - 8)`.
* A179763: the binary expansions of the terms of A179757 (most significant bit first),
  concatenated into one sequence of `0`s and `1`s.
* `A179757(n) = A014486(A179756(n))`, where A014486 lists the totally balanced binary sequences
  (Dyck words read as binary numbers) in increasing order, and A179756 is the sequence of iterates
  of A122237 starting from `8`: `A179756(1) = 8`, `A179756(n + 1) = A122237(A179756(n))`.
* `A122237 = A057548 ∘ A082358`, signature permutations of Catalan automorphisms: A057548 plants
  a tree under a new root, and `A082358 = FORK(A123496)` (comment of A082358). A123496 is the
  nonrecursive automorphism given by its Scheme program: `() ↦ ()`; if `car s` and `caar s` are
  pairs apply A074680 then A069770 (swap), otherwise apply A074680 alone, where A074680 rotates
  `((a . b) . c) ↦ (a . (b . c))` and maps `(() . b) ↦ (b . ())`. This gives
  `(((x . y) . b) . c) ↦ ((b . c) . (x . y))`, `((() . b) . c) ↦ (() . (b . c))`,
  `(() . b) ↦ (b . ())`. FORK (A122201) applies the automorphism at the root, then recurses into
  both branches of the result; spelled out, this is the four cases of `a082358` below.

Conventions.
* Catalan structures are S-expressions (rooted plane binary trees) `SExp`, as in Karttunen's
  programs. The S-expression `(a . b)` corresponds to the totally balanced binary word
  `1 w(a) 0 w(b)` (`SExp.bits`), and `()` to the empty word; under this bijection the position
  of a tree in A014486 is the index used by the signature permutations, and `SExp.toNat` is the
  term of A014486 (the word read in base 2). So `A179757(n)` is `toNat` of the `n`-th iterate of
  the tree map `a122237`, started from the tree `((()))`, whose word is `111000`
  (`A014486(8) = 56`). We work with the trees directly; no ranking or unranking is needed.
* Indices follow the OEIS offsets (`1` for A179756, A179757, A179763, A179830, A179831); the
  values at index `0` are junk and never used.
* `a179763 k` is the `k`-th digit of the concatenation of the binary expansions of
  `A179757(1), ..., A179757(k)`: each of them has at least one digit, so the first `k` rows
  contain position `k`.
* Row `n` of A179763 has `2(n + 2)` digits (the `n`-th tree has `n + 2` nodes), so
  `A179830(n) = A179763((n + 2)^2 - 8)` is the `n`-th binary digit of `A179757(n)`, counted from
  the most significant one.
* Numerical check: a Python transcription of these definitions reproduces the listed terms of
  A074680, A123496, A082358, A122237, A179756, A179757, A179763, A179830, A179831 (and its b-file,
  `n = 1..256`), A179832 and A179834, and finds `A179831(m) = 1` for all `165 ≤ m ≤ 20000`, the
  last zero being at `m = 164`.
-/

namespace OMA.S_oeis_a179832

/-- S-expressions, i.e. rooted plane binary trees: `nil` is `()` and `cons a b` is `(a . b)`. -/
inductive SExp where
  | nil : SExp
  | cons (car cdr : SExp) : SExp

namespace SExp

/-- The number of `cons` nodes (the size of the Catalan structure). -/
def size : SExp → ℕ
  | nil => 0
  | cons a b => a.size + b.size + 1

/-- The totally balanced binary word of an S-expression: `(a . b) ↦ 1 w(a) 0 w(b)`, `() ↦ ε`. -/
def bits : SExp → List ℕ
  | nil => []
  | cons a b => [1] ++ a.bits ++ [0] ++ b.bits

/-- The word `bits s` read as a binary number (most significant digit first): the term of
A014486 that encodes `s`. -/
def toNat (s : SExp) : ℕ :=
  Nat.ofDigits 2 s.bits.reverse

end SExp

open SExp

/-- The Catalan automorphism A082358 = FORK(A123496): apply A123496 at the root, then recurse
into both branches of the result. -/
def a082358 : SExp → SExp
  | nil => nil
  | cons (cons (cons x y) b) c => cons (a082358 (cons b c)) (a082358 (cons x y))
  | cons (cons nil b) c => cons (a082358 nil) (a082358 (cons b c))
  | cons nil b => cons (a082358 b) (a082358 nil)
termination_by s => s.size
decreasing_by all_goals simp only [SExp.size]; omega

/-- A057548: plant a tree under a new root, `s ↦ (s . ())`, i.e. `w ↦ 1 w 0`. -/
def a057548 (s : SExp) : SExp :=
  cons s nil

/-- A122237 = A057548 ∘ A082358, as a map on trees. -/
def a122237 (s : SExp) : SExp :=
  a057548 (a082358 s)

/-- The tree of A179756(n) (`n ≥ 1`): the `(n - 1)`-th iterate of A122237 from the tree
`((()))`, which is A014486(8) = 56 = `111000` in binary. -/
def a179756Tree (n : ℕ) : SExp :=
  a122237^[n - 1] (cons (cons (cons nil nil) nil) nil)

/-- `a179757 n = A179757(n) = A014486(A179756(n))`: `56, 228, 932, 3736, 15512, ...` -/
def a179757 (n : ℕ) : ℕ :=
  (a179756Tree n).toNat

/-- `a179763 k = A179763(k)`: the `k`-th digit of the binary expansions of A179757(1),
A179757(2), ... (most significant digit first), concatenated: `1, 1, 1, 0, 0, 0, 1, 1, 1, ...` -/
def a179763 (k : ℕ) : ℕ :=
  ((List.range' 1 k).flatMap fun n => (Nat.digits 2 (a179757 n)).reverse).getD (k - 1) 0

/-- `a179830 n = A179830(n) = A179763((n + 2)^2 - 8)`, the first central column of A179757:
`1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, ...` -/
def a179830 (n : ℕ) : ℕ :=
  a179763 ((n + 2) ^ 2 - 8)

/-- `a179831 n = A179831(n) = A179830(4n + 1)`: `0, 0, 0, 0, 1, 0, 0, 1, 1, 0, ...` -/
def a179831 (n : ℕ) : ℕ :=
  a179830 (4 * n + 1)

/-- The set of terms of A179832: the positions `n ≥ 1` of the ones in A179831. -/
def a179832Terms : Set ℕ :=
  {n | 1 ≤ n ∧ a179831 n = 1}

/-- Conjecture in OEIS A179832: from `a(46) = 165` onward, all integers `≥ 165` are present,
i.e. every `m ≥ 165` is a position of a one in A179831. -/
theorem main : ∀ m : ℕ, 165 ≤ m → m ∈ a179832Terms := by
  sorry

end OMA.S_oeis_a179832
