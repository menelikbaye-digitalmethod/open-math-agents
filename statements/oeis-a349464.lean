import Mathlib

/-!
# OEIS A349464: the `c_i` coefficients of the standard form decomposition of `U(1,X)`

Source: https://oeis.org/A349464
Credit: @synrize

A349464 (Arseniy Sheydvasser, 2021) lists the coefficients `c_i` of the standard form
decomposition of `U(1,X)`, the Ulam sequence starting with `1, X` in the ordered abelian group of
linear integer polynomials in `X`, ordered lexicographically.  Its data line starts

  0, 2, 2, 4, 5, 5, 8, 10, 11, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 32, ...

Per the entry, `U(1,X)` is the unique set of linear integer polynomials such that `1, X` are its
two smallest elements; for any interval `[P,Q]`, `U(1,X)` intersect `[P,Q]` has a minimum and a
maximum; and an element `u > X` is in `U(1,X)` iff it is the smallest element larger than the
maximum of `U(1,X)` intersect `[1, u - 1]` which can be written as a sum of two distinct elements
of `U(1,X)` in exactly one way.  `U(1,X)` is the union of intervals `[a_i X + b_i, c_i X + d_i]`
with `c_i X + d_i + 1 < a_(i+1) X + b_(i+1)`.  The entry gives the first four intervals:
`[1, 1]`, `[X, 2X]`, `[2X + 2, 2X + 2]`, `[4X, 4X]`, so `c_0, c_1, c_2, c_3 = 0, 2, 2, 4`,
matching the data line.  The entry records the conjecture (shared by A349462 - A349465; stated for
all four coefficient sequences): for all `k` and `n > 3`,
`U(1,n) intersect [1, c_k n + d_k + 1] = eval_n(U(1,X) intersect [1, c_k X + d_k + 1])`,
where `U(1,n)` is the classical Ulam sequence starting with `1, n` and `eval_n` is the evaluation
map sending `X` to `n`.

Conventions: `p : ℤ × ℤ` stands for `p.1 X + p.2`, with the lexicographic order `lexLe`.
`main` quantifies over every set `S` with the defining properties above and every standard form
decomposition `(a, b, c, d)` of it (indexed by `i : ℕ` in increasing order, the decomposition
having infinitely many intervals), and over every family `T n` of Ulam sets: `1, n` are the two
smallest elements of `T n`, and `u > n` is in `T n` iff it is a sum of two distinct elements of
`T n` in exactly one way.  A count of representations is a `Set.ncard`, which is `0` for an
infinite set, so `= 1` means exactly one.  The map `eval_n` is read interval by interval, i.e.
`eval_n([a_i X + b_i, c_i X + d_i])` is the integer interval `[a_i n + b_i, c_i n + d_i]` (read
pointwise on the infinite lexicographic set, the image would be unbounded and the equality could
not hold); so the conjecture says that the integers `m` in `[1, c_k n + d_k + 1]` lying in
`U(1,n)` are exactly those in `[a_i n + b_i, c_i n + d_i]` for some `i ≤ k`.

Data check: using the first eight intervals
`[a_i, b_i, c_i, d_i] = [0,1,0,1], [1,0,2,0], [2,2,2,2], [4,0,4,0], [4,2,5,-1], [5,1,5,1],
[7,3,8,1], [10,2,10,2]` (the `a_i` and `b_i` from A349462, A349463, the `c_i` from A349464 and the
`d_i` from A349465), the equivalence of `main` was verified by direct computation of the classical
Ulam sequences `U(1,n)` for all `4 ≤ n ≤ 60` and all `k ≤ 7`: the integers of `U(1,n)` below
`c_k n + d_k + 1` are exactly those lying in one of the first `k + 1` evaluated intervals.
-/

namespace OMA.S_oeis_a349464

/-- Lexicographic `≤` on `ℤ × ℤ`, where `(a, b)` stands for `a X + b`. -/
def lexLe (p q : ℤ × ℤ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Lexicographic `<` on `ℤ × ℤ`. -/
def lexLt (p q : ℤ × ℤ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- The lexicographic interval `[P, Q]`. -/
def Icc' (P Q : ℤ × ℤ) : Set (ℤ × ℤ) := {R | lexLe P R ∧ lexLe R Q}

/-- `v` is a sum of two distinct elements of `S` in exactly one way. -/
def Rep1 (S : Set (ℤ × ℤ)) (v : ℤ × ℤ) : Prop :=
  Set.ncard {p : (ℤ × ℤ) × (ℤ × ℤ) | p.1 ∈ S ∧ p.2 ∈ S ∧ lexLt p.1 p.2 ∧ p.1 + p.2 = v} = 1

/-- `m` is the lexicographic maximum of `A`. -/
def IsMax' (A : Set (ℤ × ℤ)) (m : ℤ × ℤ) : Prop := m ∈ A ∧ ∀ r ∈ A, lexLe r m

/-- `S` has the defining properties of `U(1,X)` (here `1 = (0, 1)` and `X = (1, 0)`). -/
def IsUX (S : Set (ℤ × ℤ)) : Prop :=
  (0, 1) ∈ S ∧ (1, 0) ∈ S ∧ (∀ u ∈ S, u = (0, 1) ∨ u = (1, 0) ∨ lexLt (1, 0) u) ∧
  (∀ P Q : ℤ × ℤ, (S ∩ Icc' P Q).Nonempty →
    (∃ m ∈ S ∩ Icc' P Q, ∀ r ∈ S ∩ Icc' P Q, lexLe m r) ∧ ∃ M, IsMax' (S ∩ Icc' P Q) M) ∧
  ∀ u : ℤ × ℤ, lexLt (1, 0) u →
    (u ∈ S ↔ ∃ m, IsMax' (S ∩ Icc' (0, 1) (u - (0, 1))) m ∧ lexLt m u ∧ Rep1 S u ∧
      ∀ v, lexLt m v → lexLt v u → ¬ Rep1 S v)

/-- `(a, b, c, d)` is the standard form decomposition of `S` into the intervals
`[a_i X + b_i, c_i X + d_i]`, listed in increasing order and separated by gaps. -/
def IsStd (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ) : Prop :=
  (∀ i, lexLe (a i, b i) (c i, d i)) ∧
  (∀ i, lexLt ((c i, d i) + (0, 1)) (a (i + 1), b (i + 1))) ∧
  S = ⋃ i, Icc' (a i, b i) (c i, d i)

/-- `T` is the Ulam set `U(1,n)`: `1, n` are its two smallest elements, and `u > n` is in it iff
`u` is a sum of two distinct elements of `T` in exactly one way. -/
def IsUlam (n : ℕ) (T : Set ℕ) : Prop :=
  1 ∈ T ∧ n ∈ T ∧ (∀ u ∈ T, u = 1 ∨ n ≤ u) ∧
  ∀ u : ℕ, n < u →
    (u ∈ T ↔ Set.ncard {p : ℕ × ℕ | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ p.1 + p.2 = u} = 1)

/-- The conjecture of A349464 (and of the sibling entries A349462, A349463, A349465): for all `k`
and `n > 3`, `U(1,n) intersect [1, c_k n + d_k + 1]` is the evaluation at `X = n` of the first
`k + 1` intervals of `U(1,X)`. -/
theorem main :
    ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
      ∀ T : ℕ → Set ℕ, (∀ n, 2 ≤ n → IsUlam n (T n)) →
        ∀ k n : ℕ, 3 < n → ∀ m : ℤ, 1 ≤ m → m ≤ c k * n + d k + 1 →
          ((∃ u ∈ T n, (u : ℤ) = m) ↔
            ∃ i ≤ k, a i * n + b i ≤ m ∧ m ≤ c i * n + d i) := by
  sorry

end OMA.S_oeis_a349464
