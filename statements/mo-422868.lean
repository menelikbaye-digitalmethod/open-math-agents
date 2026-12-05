import Mathlib

/-!
# Binary iterations, Fibonacci numbers and permutation of natural numbers

Source: https://mathoverflow.net/questions/422868

The question. Let wt(n) be the binary weight of n (OEIS A000120), ℓ(n) = ⌊log₂ n⌋ and
T(n,k) = ⌊n / 2^k⌋ mod 2, the (k+1)-th bit of n from the right. Start with
T(n, ℓ(n) - wt(n) + m + 1) where m = 0 and apply m := m + 1 until
T(n, ℓ(n) - wt(n) + m + 1) = 1; a(n) is the number of iterations needed to reach 1.
Let b(n) = a(2n+1) (1, 1, 1, 1, 2, 1, 1, 1, 2, 2, ...), c(n) = wt(n) - b(n)
(0, 0, 1, 0, 0, 1, 2, 0, 0, 0, ...), let d(n) be the sequence of numbers k such that c(k) > 0
and c(k-1) = c(k+1) = 0 (3, 39, 75, 143, 147, 279, ...), e(n) = ℓ(d(n)) (the value 1 once,
then 5, 6, 7, 7, 8, 8, 8, 9 (five times), 10 (eight times), ...), and
f(n) = (d(n) - 2^e(n) + 1)/4 with f(1) = 1 (1, 2, 3, 4, 5, 6, 7, 9, 8, 10, ...). The question
makes two conjectures:
* Conjecture: the numbers of occurrence of different values of e(n) is the sequence of
  Fibonacci numbers.
* Conjecture: f(n) is the sequence of permutation of natural numbers.

Formalisation notes.
* `wt n = (Nat.digits 2 n).sum`, `ell n = Nat.log 2 n` and `T n k = n / 2 ^ k % 2`.
* `a n` is the least m ≥ 1 with T(n, ℓ(n) - wt(n) + m + 1) = 1: the update m := m + 1 is
  applied at least once (the listed data force this: b(1) = a(3) = 1 although T(3, 0) = 1).
  For n ≥ 1 we have wt(n) ≤ ℓ(n) + 1, so the bit index is a natural number and the natural
  subtraction `ell n + m + 1 - wt n` is exact. For n = 1 the set is empty and `sInf` gives 0;
  this value a(1) = b(0) is never used.
* `c` is integer valued. `IsD k` is the defining property of the terms of d; we ask k ≥ 2 so
  that c(k-1) is a term of the sequence c (k = 0 and k = 1 fail c(k) > 0 anyway). The sequence
  d lists these numbers in increasing order, indexed from 1: `d n = Nat.nth IsD (n - 1)`.
* First conjecture. The listed data show the value 1 once, the values 2, 3, 4 never, and the
  values 5, 6, 7, 8, 9, 10 exactly 1, 1, 2, 3, 5, 8 times. The precise form stated is: for
  every L, the number of indices n ≥ 1 with e(n) = L is 1 if L = 1 and Fib(L - 4) otherwise
  (`Nat.fib 0 = 0`, `Nat.fib 1 = 1`, and L - 4 is truncated, so L = 0, 2, 3, 4 give 0). The
  count is an `encard`, so it also says that these sets are finite.
* Second conjecture. For n ≥ 2, `d n - 2 ^ e n + 1` is a natural number (2^e(n) ≤ d(n)); the
  statement includes that it is divisible by 4, so f(n) is the integer of the question, and
  that `f` maps the positive integers bijectively onto the positive integers.
* Not stated: the UPD conjecture (starting with T(n,m) instead, the counts for e'(n) would be
  Narayana's cows sequence A000930). The modified rule is not pinned down: replacing
  T(n, ℓ(n) - wt(n) + m + 1) by T(n,m) in the definition of a, with m starting at 1 or at 0,
  gives no k below 2^16 with c(k) > 0 and c(k-1) = c(k+1) = 0 (checked by computer), so
  the listed values of e'(n) cannot be reproduced. The remark that f(n) - 1 seems to be A243571 is not stated either.
-/

namespace OMA.S_mo_422868

/-- wt(n): the number of 1's in the binary expansion of n (OEIS A000120). -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- ℓ(n) = ⌊log₂ n⌋. -/
def ell (n : ℕ) : ℕ := Nat.log 2 n

/-- T(n,k) = ⌊n / 2^k⌋ mod 2, the (k+1)-th bit of n from the right. -/
def T (n k : ℕ) : ℕ := n / 2 ^ k % 2

/-- a(n): the number of updates m := m + 1, starting from m = 0, needed to reach
T(n, ℓ(n) - wt(n) + m + 1) = 1, i.e. the least m ≥ 1 for which this bit is 1. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ T n (ell n + m + 1 - wt n) = 1}

/-- b(n) = a(2n+1). -/
noncomputable def b (n : ℕ) : ℕ := a (2 * n + 1)

/-- c(n) = wt(n) - b(n). -/
noncomputable def c (n : ℕ) : ℤ := (wt n : ℤ) - (b n : ℤ)

/-- The numbers k with c(k) > 0 and c(k-1) = c(k+1) = 0. -/
def IsD (k : ℕ) : Prop := 2 ≤ k ∧ 0 < c k ∧ c (k - 1) = 0 ∧ c (k + 1) = 0

/-- d(n), n ≥ 1: the n-th number k with `IsD k`, in increasing order (d(1) = 3). -/
noncomputable def d (n : ℕ) : ℕ := Nat.nth IsD (n - 1)

/-- e(n) = ℓ(d(n)). -/
noncomputable def e (n : ℕ) : ℕ := ell (d n)

/-- f(n) = (d(n) - 2^e(n) + 1)/4 with f(1) = 1. -/
noncomputable def f (n : ℕ) : ℕ := if n = 1 then 1 else (d n - 2 ^ e n + 1) / 4

theorem main :
    (∀ L : ℕ, {n : ℕ | 1 ≤ n ∧ e n = L}.encard =
      ((if L = 1 then 1 else Nat.fib (L - 4) : ℕ) : ℕ∞)) ∧
    (∀ n : ℕ, 2 ≤ n → 4 ∣ d n - 2 ^ e n + 1) ∧
    Set.BijOn f {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_mo_422868
