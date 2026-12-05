import Mathlib

/-!
# A344962: a(n) is the position in A341258 of the reversal of the n-th word in A341258.

Source: https://oeis.org/A344962
Credit: @timlantin

Conjecture (Clark Kimberling, Jul 10 2021, in the comments of A344962):
a(n) = A344682(n) for n >= 1.

Every sequence is defined from its own OEIS entry.

* A341258 (Kimberling): let s be the lower Wythoff sequence A000201, s(m) = floor(m*phi), and
  t its complement in the positive integers (A001950). For n >= 1, s'(n) is the number of s(i)
  that are <= n-1 and t'(n) is the number of t(i) that are <= n-1. Then w(1) = 0, w(t(1)) = 1
  (and t(1) = 2), and w(n) = 0w(s'(n)) if n is in s, w(n) = 1w(t'(n)) if n is in t.
  A341258 is the concatenation of the words w(1), w(2), ...
* A344962: a(n) is the position k of the word reverse(w(n)) in the list w(1), w(2), ...
* A003754 (offset 1): numbers with no adjacent 0's in binary expansion, in increasing order;
  A003754(1) = 0.
* A059893 (offset 1): if n = 1ab..yz in binary then A059893(n) = 1zy..ba.
* A022290: replace 2^k in the binary expansion of n with Fibonacci(k+2).
* A344682 (Sigrist): a(0) = 0, and a(n) = A022290(A059893(A003754(n+1))) for n > 0.

`Nat.digits 2 n` lists the binary digits of n with the least significant digit first.
-/

namespace OMA.S_oeis_a344962

open Classical in
/-- `n` is a term of the lower Wythoff sequence A000201, `s(m) = floor(m * phi)`, `m >= 1`. -/
noncomputable def inS (n : ℕ) : Bool :=
  decide (∃ m : ℕ, 0 < m ∧ n = ⌊(m : ℝ) * Real.goldenRatio⌋₊)

/-- `s'(n)`: the number of terms of `s` that are `<= n - 1` (A005206). -/
noncomputable def sCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).filter (fun k => inS k = true)).card

/-- `t'(n)`: the number of terms of `t` that are `<= n - 1` (A060144), where `t` lists the
positive integers that are not terms of `s`. -/
noncomputable def tCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).filter (fun k => inS k = false)).card

/-- The word `w(n)` of A341258, for `n >= 1`, as a list of digits 0 and 1 (first letter first).
The value at `n = 0` is outside the range of the sequence and is never used for `n >= 1`. -/
noncomputable def w (n : ℕ) : List ℕ :=
  if n = 0 then []
  else if n = 1 then [0]
  else if n = 2 then [1]
  else if inS n = true then 0 :: w (sCount n)
  else 1 :: w (tCount n)
termination_by n
decreasing_by
  · have h : sCount n ≤ n - 1 := by
      unfold sCount
      calc _ ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_filter_le _ _
        _ = n - 1 := by simp
    omega
  · have h : tCount n ≤ n - 1 := by
      unfold tCount
      calc _ ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_filter_le _ _
        _ = n - 1 := by simp
    omega

/-- A344962: the position `k >= 1` with `w(k) = reverse(w(n))`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ w k = (w n).reverse}

/-- Membership in A003754: no two adjacent 0's in the binary expansion. -/
def NoAdjZeros (m : ℕ) : Prop :=
  ¬ [0, 0] <:+: Nat.digits 2 m

/-- A003754 (offset 1): the n-th number with no adjacent 0's in binary expansion. -/
noncomputable def A003754 (n : ℕ) : ℕ :=
  Nat.nth NoAdjZeros (n - 1)

/-- A059893 (offset 1): reverse the order of all but the most significant binary digit. -/
def A059893 (n : ℕ) : ℕ :=
  Nat.ofDigits 2 ((Nat.digits 2 n).dropLast.reverse ++ [1])

/-- A022290: `a(n) = Sum_{k >= 0} A030308(n, k) * Fibonacci(k + 2)`. -/
def A022290 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (Nat.digits 2 n).length, (Nat.digits 2 n).getD k 0 * Nat.fib (k + 2)

/-- A344682: `a(0) = 0`, and `a(n) = A022290(A059893(A003754(n + 1)))` for `n > 0`. -/
noncomputable def A344682 (n : ℕ) : ℕ :=
  if n = 0 then 0 else A022290 (A059893 (A003754 (n + 1)))

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A344682 n := by
  sorry

end OMA.S_oeis_a344962
