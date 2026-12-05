import Mathlib

/-!
# A379703: antidiagonal sums of A343052

Source: https://oeis.org/A379703
Credit: @marcusbuffett

Conjecture recorded in A379703: a(n) = A273790((n-1)/2) for n odd and > 1.

Definitions.
* A343052 (offset 3,1) is the table T(k, n), k >= 3, n >= 1, of the minimum vertex sum in a
  perimeter-magic k-gon of order n. It is given here by the formula of the entry,
  T(k, n) = k*(1 + k + (n mod 2)*(1 - (k mod 2)))/2.
* A379703 (offset 0) is the sequence of ascending antidiagonal sums of A343052: a(m) is the sum of
  T(k, m+1-k) over 3 <= k <= m, so a(0) = a(1) = a(2) = 0, a(3) = 6, a(4) = 18, a(5) = 31.
* A273790 is the sequence of partial sums of the number of ON cells in stage n of the
  two-dimensional cellular automaton defined by Rule 931 on the 5-celled von Neumann neighborhood,
  with the definitions of the merged statement https://oeis.org/A273790 (by @longling12): stage
  zero has one ON cell at the origin; the rule updates the whole integer plane using bit c + 2s of
  931, with s the sum of the four orthogonal neighbors and c the center; the count uses the square
  [-n,n] by [-n,n] at stage n; partial sums include stages 0 through n.
-/

namespace OMA.S_oeis_a379703

/-- A343052: T(k, n) = k*(1 + k + (n mod 2)*(1 - (k mod 2)))/2. -/
def T (k n : ℕ) : ℕ := k * (1 + k + (n % 2) * (1 - k % 2)) / 2

/-- A379703: the ascending antidiagonal sums of A343052. -/
def A379703 (m : ℕ) : ℕ := ∑ k ∈ Finset.Icc 3 m, T k (m + 1 - k)

/-- One stage of the Rule 931 cellular automaton on the von Neumann neighborhood. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 931 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

/-- The number of ON cells at stage n (in the square [-n,n] by [-n,n]). -/
def onCount (n : ℕ) : ℤ :=
  (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
    state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ)

/-- A273790: partial sums of `onCount`. -/
def A273790 (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), onCount j

theorem main : ∀ n : ℕ, 1 < n → Odd n → (A379703 n : ℤ) = A273790 ((n - 1) / 2) := by
  sorry

end OMA.S_oeis_a379703
