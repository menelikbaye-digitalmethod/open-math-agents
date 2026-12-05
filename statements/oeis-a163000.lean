import Mathlib

/-!
# A163000: Count of integers x in [0,n] satisfying A000120(x) + A000120(n-x) = A000120(n) + 1.

Source: https://oeis.org/A163000
Credit: @thatoneguy006

The conjecture stated here, from the entry (R. J. Mathar, Jul 28 2017, from Davis and Webb):

  Conjecture: a(n) = A033264(n)*2^(A000120(n)-1).

Definitions.
* A000120(m) is the number of 1's in the binary expansion of m.
* A033264(m) is the number of blocks 10 in the binary expansion of m (written with the most
  significant digit first). In `Nat.digits 2 m` (least significant digit first) such a block is a
  digit 0 immediately followed by a digit 1.
* a(n), offset 0, counts the x with 0 <= x <= n and A000120(x) + A000120(n-x) = A000120(n) + 1.
  With these definitions a(0..33) and A033264(0..33) are the data of the entries.
* The conjecture is stated for n >= 1, where A000120(n) >= 1 and the exponent is a natural number
  (for n = 0 both sides are 0 under any reading).
-/

namespace OMA.S_oeis_a163000

/-- A000120: the binary weight. -/
def A000120 (m : ℕ) : ℕ := (Nat.digits 2 m).count 1

/-- A033264: the number of blocks `10` in the binary expansion (a `0` digit directly below a `1`
digit in `Nat.digits 2`). -/
def A033264 (m : ℕ) : ℕ :=
  ((List.range (Nat.digits 2 m).length).filter (fun k =>
    (Nat.digits 2 m).getD k 0 = 0 ∧ (Nat.digits 2 m).getD (k + 1) 0 = 1)).length

/-- A163000(n). -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun x => A000120 x + A000120 (n - x) = A000120 n + 1)).card

/-- The conjecture of Davis and Webb, as recorded by Mathar. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = A033264 n * 2 ^ (A000120 n - 1) := by
  sorry

end OMA.S_oeis_a163000
