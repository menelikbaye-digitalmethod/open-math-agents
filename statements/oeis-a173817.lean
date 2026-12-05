import Mathlib
/-! # A173817: Half of a row sum of Gilbreath's triangle (A036262)
Source: https://oeis.org/A173817

In the infinite array of successive absolute differences, `difference d i`
is the order-`d` difference starting at the `i`-th prime (zero-based).
The finite rows of the triangle are the right edges of the successive
finite prime triangles: row `n` is formed from the first `n+1` primes,
taking the last entry at each difference order from `0` to `n`.
-/
namespace OMA.S_oeis_a173817
noncomputable section

def difference : ℕ → ℕ → ℕ
  | 0, i => Nat.nth Nat.Prime i
  | d + 1, i => Nat.dist (difference d i) (difference d (i + 1))

def triangle (n k : ℕ) : ℕ := difference k (n - k)

def rowSum (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), triangle n k

def a173817 (n : ℕ) : ℕ := rowSum n / 2

theorem main :
    a173817 0 = 1 ∧
    (∀ n, 2 * a173817 n = rowSum n) ∧
    (∀ n, a173817 (n + 1) =
      Nat.nth Nat.Prime (n + 1) / 2 + difference (n + 1) 0 / 2 + 1 +
        ∑ k ∈ Finset.range n, difference (k + 1) (n - k) / 2) ∧
    (∀ d, difference (d + 1) 0 % 2 = 1 ∧
      ∀ i, 0 < i → difference (d + 1) i % 2 = 0) ∧
    (∀ d m, let s := ∑ i ∈ Finset.range (m + 1), difference (d + 1) i
      (s : ℚ) / 2 = ((s / 2 : ℕ) : ℚ) + 1 / 2) := by
  sorry
end
end OMA.S_oeis_a173817
