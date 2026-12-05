import Mathlib

/-!
# A363683: Powers with the same initial decimal digit

Source: https://oeis.org/A363683
-- Credit: @julianibarz

Statement:
Conjecture: all terms are positive.

Conventions:
- The array indices n and k are positive integers. A(n, k) is the least
  positive integer e for which n^e and k^e have the same initial decimal
  digit, and is -1 if no such e exists. Values therefore lie in the integers.
- Mathlib lists digits from least significant to most significant, so the
  reversed list supplies the initial digit. The value at zero is unused.
- The sequence has offset 1 (OEIS offset field 1,2). Its antidiagonals are
  (1,1); (1,2),(2,1); (1,3),(2,2),(3,1); and so on.
- The sequence definition at index zero is unused; main concerns indices >= 1.
-/

namespace OMA.S_oeis_a363683

def initialDigit (n : ℕ) : ℕ :=
  (Nat.digits 10 n).reverse.headD 0

noncomputable def array (n k : ℕ) : ℤ := by
  classical
  exact if h : ∃ e : ℕ, 0 < e ∧ initialDigit (n ^ e) = initialDigit (k ^ e) then
    (Nat.find h : ℤ)
  else -1

def antidiagonalPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | i + 1 =>
      let p := antidiagonalPair i
      if p.2 = 1 then (1, p.1 + 1) else (p.1 + 1, p.2 - 1)

noncomputable def sequence (i : ℕ) : ℤ :=
  let p := antidiagonalPair (i - 1)
  array p.1 p.2

theorem main : ∀ i : ℕ, 1 ≤ i → 0 < sequence i := by
  sorry

end OMA.S_oeis_a363683
