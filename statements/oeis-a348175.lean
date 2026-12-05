import Mathlib

/-!
# A348175: Scheuerle's formula T(n, k) = A119733(A030109(2^n + k))

Source: https://oeis.org/A348175
Credit: @ivillar

Status: open conjecture (Thomas Scheuerle, Sep 24 2025; stated in the entry without proof)

A348175 (offset 0): irregular table T(n, k), 0 ≤ k ≤ 2^n - 1, read by rows, with T(0, 0) = 0,
T(n, k) = T(n-1, k/2) when k is even and T(n, k) = 3*T(n-1, (k-1)/2) + 2^(n-1) when k is odd;
rows 0; 0, 1; 0, 2, 1, 5; 0, 4, 2, 10, 1, 7, 5, 19; ...

A030109(m): write m in binary, reverse the bits, subtract 1, divide by 2.
A119733 (offsets of the nodes of the reverse Collatz tree): a(0) = 0, a(2m) = 2*a(m) and
a(2m+1) = 2*a(m) + 3^wt(m), where wt(m) = A000120(m) is the number of 1's in the binary expansion of m
(the recurrence of its formula section and Mathematica program, which generates its data).

Conjecture (Thomas Scheuerle, Sep 24 2025): T(n, k) = A119733(A030109(2^n + k)).

Formalization: `T n k` is the defining recurrence of A348175, `A030109` reverses the binary digits
(`Nat.digits 2` lists them least significant first), and wt(m) is the sum of the binary digits of m.
`main` asserts the formula for every row n and every k with 0 ≤ k ≤ 2^n - 1.
-/

namespace OMA.S_oeis_a348175

/-- T(n, k) of A348175 (only 0 ≤ k ≤ 2^n - 1 is used). -/
def T : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => if k % 2 = 0 then T n (k / 2) else 3 * T n ((k - 1) / 2) + 2 ^ n

/-- A030109(m): write m in binary, reverse the bits, subtract 1, divide by 2. -/
def A030109 (m : ℕ) : ℕ := (Nat.ofDigits 2 (Nat.digits 2 m).reverse - 1) / 2

/-- A119733: a(0) = 0, a(2m) = 2*a(m), a(2m+1) = 2*a(m) + 3^wt(m). -/
def A119733 (m : ℕ) : ℕ :=
  if h : m = 0 then 0
  else if m % 2 = 0 then 2 * A119733 (m / 2)
  else 2 * A119733 ((m - 1) / 2) + 3 ^ (Nat.digits 2 ((m - 1) / 2)).sum
termination_by m
decreasing_by all_goals omega

/-- Scheuerle's formula. -/
theorem main : ∀ n k : ℕ, k < 2 ^ n → T n k = A119733 (A030109 (2 ^ n + k)) := by
  sorry

end OMA.S_oeis_a348175
