import Mathlib

/-!
# A293181: Irregular triangle read by rows: T(n,k) is the number of k-partitions of {1..2n} that are invariant under a permutation consisting of n 2-cycles (1 <= k <= 2n).

Source: https://oeis.org/A293181 (OEIS Foundation, CC BY-SA 4.0)
Related entries: https://oeis.org/A000085 and https://oeis.org/A038205
Credit: @marcusbuffett

Entry A293181, offset 1.
Data: 1, 1, 1, 3, 2, 1, 1, 7, 10, 9, 3, 1, 1, 15, 38, 53, 34, 18, 4, 1, ...
Formula section:
  T(m,k) = [m>0]*(k*T(m-1,k)+T(m-1,k-1)+T(m-1,k-2)) + [m==0]*[k==0]. - Robert A. Russell
  Conjecture: T(n,k) = R(n,k)-R(n,k-1), with
  R(n,k) = Sum_{m=0..k} m^n*A000085(m)*A038205(k-m)/(m!*(k-m)!). - Mikhail Kurkov, Jun 26 2018

Formalization notes:
* T n k is defined for all n, k >= 0 by the recurrence of Robert A. Russell from the entry
  (it gives T(0,0) = 1, T(n,0) = 0 for n > 0 and T(n,k) = 0 for k > 2n, and reproduces the
  data). The pattern k + 2 covers the general case, and the cases k = 0, 1 drop the
  terms with negative index.
* A000085 (involutions) is defined by a(0) = a(1) = 1, a(n) = a(n-1) + (n-1)*a(n-2), and
  A038205 (permutations with no cycles of length 1 or 2) by b(0) = 1, b(1) = b(2) = 0,
  b(n) = (n-1)*b(n-1) + (n-1)*(n-2)*b(n-3) (Peter Bala, formula section of A038205).
* R n k is computed in the rationals, with 0^0 = 1, and R(n,-1) is the empty sum 0. The
  theorem asserts the identity for all n, k >= 0, which contains the triangle's range.
-/

namespace OMA.S_oeis_a293181

/-- The triangle T(n,k), by Russell's recurrence. -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => 0
  | n + 1, 1 => T n 1 + T n 0
  | n + 1, k + 2 => (k + 2) * T n (k + 2) + T n (k + 1) + T n k

/-- A000085: number of involutions of [n]. -/
def a85 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => a85 (n + 1) + (n + 1) * a85 n

/-- A038205: number of permutations of [n] with all cycles of length at least 3. -/
def a38205 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => (n + 2) * a38205 (n + 2) + (n + 2) * (n + 1) * a38205 n

/-- Kurkov's R(n,k). -/
def R (n k : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (k + 1), (m : ℚ) ^ n * (a85 m : ℚ) * (a38205 (k - m) : ℚ) /
    ((m.factorial : ℚ) * ((k - m).factorial : ℚ))

theorem main : ∀ n k : ℕ, (T n k : ℚ) = R n k - (if k = 0 then 0 else R n (k - 1)) := by
  sorry

end OMA.S_oeis_a293181
