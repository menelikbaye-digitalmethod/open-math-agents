import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat

/-!
# Interesting conjecture by Sequence Machine (MathOverflow 468217)

Source: https://mathoverflow.net/questions/468217/interesting-conjecture-by-sequence-machine

Let:
- `s(n)` be the lower Wythoff sequence (OEIS A000201): `s(n) = floor(n * phi) = (n + sqrtint(5 * n^2)) / 2`;
- `t(n)` be the upper Wythoff sequence (OEIS A001950): `t(n) = s(n) + n`;
- `s'(n)` be the number of `i >= 1` with `s(i) <= n - 1` (OEIS A005206 shifted) and
  `t'(n)` be the number of `i >= 1` with `t(i) <= n - 1` (OEIS A060144);
- `w(n)` be the `n`-th word in the `s`-induced ordering of all `01`-words (OEIS A341258):
  `w(1) = 0`, `w(2) = 1`, `w(n) = 0 w(s'(n))` if `n` is in `s`, and `w(n) = 1 w(t'(n))` otherwise;
- `a(n)` be the position in A341258 of the binary complement of `w(n)` (OEIS A344960);
- `b(n)` be the maximal Fibonacci tree (OEIS A345253), generated from root `b(1) = 1` by
  left child `L(m) = m + F(Finv(m))` and right child `R(m) = m + F(Finv(m) + 1)` where
  `Finv(m)` is the lower Fibonacci inverse (OEIS A130233, maximal `k` with `F(k) <= m`);
- `c(n)` be the `n`-th positive integer whose binary expansion has the same number of trailing
  `0` bits as other `0` bits (OEIS A353654: `1, 3, 7, 10, 15, ...`);
- `d(n)` be OEIS A030109: write `n` in binary, reverse bits, subtract `1`, divide by `2`.

Conjecture (Sequence Machine, MO 468217): for every `n >= 1`,
`a(n) = b(d(c(n + 2))) - 1`.
-/

namespace OMA.S_mo_468217

/-- Lower Wythoff sequence (OEIS A000201): `s(n) = floor(n * (1 + sqrt 5) / 2)`. -/
def s (n : ℕ) : ℕ :=
  (n + Nat.sqrt (5 * n * n)) / 2

/-- Upper Wythoff sequence (OEIS A001950): `t(n) = s(n) + n`. -/
def t (n : ℕ) : ℕ :=
  s n + n

/-- Number of indices `i >= 1` with `s(i) <= n - 1` (`s'(n)` in OEIS A341258). -/
def sCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).filter (fun i => s i ≤ n - 1)).card

/-- Number of indices `i >= 1` with `t(i) <= n - 1` (`t'(n)` in OEIS A341258). -/
def tCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).filter (fun i => t i ≤ n - 1)).card

/-- The `s`-induced ordering of all binary words (OEIS A341258), 1-indexed,
encoding `0` as `false` and `1` as `true`. -/
def w (n : ℕ) : List Bool :=
  if n = 0 then []
  else if n = 1 then [false]
  else if n = 2 then [true]
  else if ∃ i ≤ n, 1 ≤ i ∧ s i = n then false :: w (sCount n)
  else true :: w (tCount n)
termination_by n
decreasing_by
  · exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp; omega)
  · exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp; omega)

/-- Position in A341258 of the binary complement of the `n`-th word (OEIS A344960). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ w m = (w n).map (!·)}

/-- Lower Fibonacci inverse (OEIS A130233): maximal `k` such that `Nat.fib k <= m`. -/
noncomputable def finv (m : ℕ) : ℕ :=
  sInf {k : ℕ | m < Nat.fib (k + 1)}

/-- Maximal Fibonacci tree (OEIS A345253), 1-indexed level-order arrangement of the positive
integers: root `b(1) = 1`, left child `b(2n) = b(n) + F(finv(b(n)))`, right child
`b(2n+1) = b(n) + F(finv(b(n)) + 1)`. -/
noncomputable def b (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else
    let m := b (n / 2)
    if n % 2 = 0 then m + Nat.fib (finv m)
    else m + Nat.fib (finv m + 1)

/-- Predicate for OEIS A353654: `k >= 1` whose binary expansion has the same number of
trailing `0` bits as non-trailing `0` bits. -/
def isBalancedZeros (k : ℕ) : Bool :=
  decide (1 ≤ k) &&
    decide (((Nat.digits 2 k).takeWhile (· == 0)).length =
      ((Nat.digits 2 k).dropWhile (· == 0)).count 0)

/-- The `n`-th positive integer (1-indexed) in OEIS A353654. -/
noncomputable def c (n : ℕ) : ℕ :=
  sInf {k : ℕ | isBalancedZeros k = true ∧
    ((Finset.Icc 1 k).filter (fun j => isBalancedZeros j = true)).card = n}

/-- OEIS A030109: write `n` in binary, reverse the bits, subtract `1`, and divide by `2`. -/
def d (n : ℕ) : ℕ :=
  (Nat.ofDigits 2 (Nat.digits 2 n).reverse - 1) / 2

/-- Main conjecture of MathOverflow 468217 (Sequence Machine):
for all `n >= 1`, `a(n) = b(d(c(n + 2))) - 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = b (d (c (n + 2))) - 1 := by sorry

end OMA.S_mo_468217
